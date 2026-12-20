//! MSAA 回退：给 UIA 完全看不到的 Chromium/CEF 界面（比如网易云音乐）提供候选条与填入。
//!
//! 这类程序的整个界面都是网页控件，UIA 树是空的；但 Chromium 仍然实现了 MSAA
//! （`IAccessible`）。对渲染窗口调用 `AccessibleObjectFromWindow(hwnd, OBJID_CLIENT)`
//! 会顺带开启 CEF 的无障碍树，之后就能从 `accFocus` 拿到当前焦点输入框：
//! 角色、状态、矩形、当前值，也能用 `put_accValue` 整体写入。
//!
//! ★ 这里同样只把纯数据交给工作线程之外；COM 接口在每次查询结束后就释放。
//! ★ 绝不记录输入框内容，日志里只有长度与规则原因。

use std::ffi::c_void;
use std::thread;
use std::time::Duration;

use log::{debug, info, warn};
use smspop_core::config::InsertMode;
use smspop_core::insertion;
use smspop_core::placement::PixelRect;
use windows::core::{IUnknown, Interface, BSTR};
use windows::Win32::Foundation::{HWND, LPARAM};
use windows::Win32::System::Com::IDispatch;
use windows::Win32::System::Variant::{
    VariantClear, VARIANT, VARIANT_0_0, VT_DISPATCH, VT_I2, VT_I4, VT_UNKNOWN,
};
use windows::Win32::UI::Accessibility::{
    AccessibleObjectFromWindow, IAccessible, ROLE_SYSTEM_TEXT,
};
use windows::Win32::UI::HiDpi::GetDpiForWindow;
use windows::Win32::UI::Input::KeyboardAndMouse::VK_END;
use windows::Win32::UI::WindowsAndMessaging::{
    EnumChildWindows, GetForegroundWindow, GetWindowThreadProcessId, OBJID_CLIENT,
    STATE_SYSTEM_FOCUSED, STATE_SYSTEM_PROTECTED, STATE_SYSTEM_READONLY,
};

use crate::interop;
use crate::typing;
use crate::worker::WriteValidity;
use crate::{FocusTarget, InsertOutcome, ProbeOutcome};

/// 离屏状态位：`WindowsAndMessaging` 里没有导出这个常量。
const STATE_SYSTEM_OFFSCREEN: u32 = 0x0001_0000;

/// CEF / Chromium 渲染窗口的类名。
const RENDER_WIDGET_CLASS: &str = "Chrome_RenderWidgetHostHWND";

/// MSAA 回退目标里"点击时还要核对一遍"的纯数据。
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MsaaTarget {
    top_hwnd: isize,
    render_hwnd: isize,
    pid: u32,
    field: FieldKey,
}

/// 输入框身份：左、上、下三个不随输入内容变化的量。
///
/// 为什么不用完整矩形：CEF 输入框会随内容变宽/变窄，但左、上、下不变。
/// 为什么不比较 MSAA 对象指针：每次 `AccessibleObjectFromWindow` 拿到的代理指针都不同。
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FieldKey {
    left: i32,
    top: i32,
    bottom: i32,
}

impl FieldKey {
    fn from_rect(rect: PixelRect) -> Self {
        Self {
            left: rect.left,
            top: rect.top,
            bottom: rect.bottom,
        }
    }
}

/// 一个焦点节点：对象本身（`child == 0`，即 CHILDID_SELF）或根对象上的子节点 ID。
struct FocusNode {
    accessible: IAccessible,
    child: i32,
}

/// 一次 MSAA 焦点探测读到的文本控件信息。
struct TextFocus {
    node: FocusNode,
    role: u32,
    state: u32,
    rect: PixelRect,
}

impl TextFocus {
    fn field(&self) -> FieldKey {
        FieldKey::from_rect(self.rect)
    }
    fn editable(&self) -> bool {
        is_editable_text(self.role, self.state)
    }
    fn protected(&self) -> bool {
        self.state & STATE_SYSTEM_PROTECTED != 0
    }
}

/// 只有"当前获得键盘焦点、可见、非只读的文本控件"才算可写。
fn is_editable_text(role: u32, state: u32) -> bool {
    role == ROLE_SYSTEM_TEXT
        && state & STATE_SYSTEM_FOCUSED != 0
        && state & STATE_SYSTEM_READONLY == 0
        && state & STATE_SYSTEM_OFFSCREEN == 0
}

/// MSAA 回退命中的结果：给候选条用的纯数据 + 留给写入阶段核对的目标信息。
pub(crate) struct Hit {
    pub outcome: ProbeOutcome,
    pub target: MsaaTarget,
}

/// 探测当前前台窗口里的 MSAA 焦点输入框。
///
/// 只有在前台是带 Chromium 渲染窗口的其他进程、并且焦点确实落在可写文本控件上时才返回
/// `Some`；其余情况返回 `None`，调用方保留 UIA 的结果。
pub(crate) fn probe(code: &str) -> Option<Hit> {
    let foreground = unsafe { GetForegroundWindow() };

    if foreground.0.is_null() {
        return None;
    }

    let mut pid = 0u32;
    unsafe {
        GetWindowThreadProcessId(foreground, Some(&mut pid));
    }

    // 不看自己：SmsPop 自己的窗口也是 WebView2（Chromium），不能把候选条弹到自己头上。
    if pid == 0 || pid == std::process::id() {
        return None;
    }

    for render in find_render_widgets(foreground) {
        let Some(root) = root_accessible(render) else {
            debug!("MSAA 取根对象失败");
            continue;
        };

        let Some(text) = read_text_focus(&root) else {
            continue;
        };

        if !text.editable() {
            continue;
        }

        let protected = text.protected();

        // ★ 只取长度；受保护（密码）框连值都不读。
        let current = if protected { None } else { read_value(&text) };
        let value_len = current
            .as_ref()
            .map(|value| value.chars().count())
            .unwrap_or(0);

        let dpi = match unsafe { GetDpiForWindow(foreground) } {
            0 => 96,
            dpi => dpi,
        };

        let target = MsaaTarget {
            top_hwnd: foreground.0 as isize,
            render_hwnd: render.0 as isize,
            pid,
            field: text.field(),
        };

        return Some(Hit {
            outcome: ProbeOutcome::Found(FocusTarget {
                target_id: 0, // 工作线程根据目标身份填入。
                auto_fill_eligible: !protected
                    && insertion::plan_automatic(current.as_deref(), Some(code)).should_write(),
                editable: true,
                skip_reason: None,
                value_len,
                is_read_only: false,
                // MSAA 拿不到插入符，用整个输入框的矩形作为候选条锚点。
                caret: Some(text.rect),
                caret_source: Some("msaa"),
                dpi,
                class_name: interop::class_name(foreground),
            }),
            target,
        });
    }

    None
}

/// 往 MSAA 焦点输入框里写 `code`。
pub(crate) fn insert(
    target: &MsaaTarget,
    code: &str,
    mode: InsertMode,
    type_delay: Duration,
    automatic: bool,
    validity: &WriteValidity,
) -> InsertOutcome {
    if code.is_empty() {
        return InsertOutcome::no("没有可用的验证码");
    }

    if !validity.active() {
        return InsertOutcome::no("请求已取消，请手动粘贴");
    }

    let Some(text) = focused_target(target) else {
        return InsertOutcome::no("焦点已改变或请求已取消，请手动粘贴");
    };

    if automatic && text.protected() {
        return InsertOutcome::no("不向密码框填入验证码");
    }

    // ★ 用户点击的这一刻才重新读一次当前值；受保护（密码）框不读。
    let current = if text.protected() {
        None
    } else {
        read_value(&text)
    };

    let plan = if automatic {
        insertion::plan_automatic(current.as_deref(), Some(code))
    } else {
        insertion::plan(current.as_deref(), Some(code))
    };

    if !plan.should_write() {
        // 日志里只有原因，没有内容
        info!("按规则不写入：{}", plan.reason);

        return InsertOutcome::no(plan.reason);
    }

    match mode {
        InsertMode::Direct => {
            let value = plan.value.unwrap_or_default();

            if !validity.active() {
                return InsertOutcome::no("焦点已改变或请求已取消，请手动粘贴");
            }

            // 写入前最后确认一次焦点
            let Some(text) = focused_target(target) else {
                return InsertOutcome::no("焦点已改变或请求已取消，请手动粘贴");
            };

            let child = child_variant(text.node.child);

            match unsafe {
                text.node
                    .accessible
                    .put_accValue(&child, &BSTR::from(value.as_str()))
            } {
                Ok(()) => {
                    info!("已把验证码直接写入目标控件（MSAA，{}）", plan.reason);

                    InsertOutcome::yes("已填入")
                }
                Err(error) => {
                    warn!("写入验证码失败（MSAA）：{error}");

                    InsertOutcome::no("写入失败，请手动粘贴")
                }
            }
        }

        InsertMode::Simulate => {
            // 补全时只敲缺的那几位；追加时是整段验证码
            let typed = plan.typed.unwrap_or_else(|| code.to_string());

            type_text_msaa(target, &typed, type_delay, validity)
        }
    }
}

/// 重新从 MSAA 读当前焦点；只有仍是同一个前台窗口里的同一个输入框时才返回。
fn focused_target(target: &MsaaTarget) -> Option<TextFocus> {
    let foreground = unsafe { GetForegroundWindow() };

    if foreground.0.is_null() || foreground.0 as isize != target.top_hwnd {
        return None;
    }

    let mut pid = 0u32;
    unsafe {
        GetWindowThreadProcessId(foreground, Some(&mut pid));
    }

    if pid != target.pid {
        return None;
    }

    let root = root_accessible(HWND(target.render_hwnd as *mut c_void))?;
    let text = read_text_focus(&root)?;

    if !text.editable() || text.field() != target.field {
        return None;
    }

    Some(text)
}

/// 模拟键盘逐字键入（`insertion.mode = "simulate"`）。
///
/// MSAA 没有 TextPattern，所以用 End 键把光标移到末尾；
/// 每敲一个字之前都重新确认前台窗口与焦点身份。字符本身复用 [`crate::typing`]，
/// 与 UIA 的模拟键入走同一套 `SendInput KEYEVENTF_UNICODE`。
fn type_text_msaa(
    target: &MsaaTarget,
    text: &str,
    delay: Duration,
    validity: &WriteValidity,
) -> InsertOutcome {
    if text.is_empty() {
        return InsertOutcome::no("没有可键入的内容");
    }

    if !validity.active() || focused_target(target).is_none() {
        return InsertOutcome::no("焦点已改变或请求已取消，无法模拟键入");
    }

    // 给焦点切换和输入法状态一点时间
    thread::sleep(Duration::from_millis(80));

    if !validity.active() || focused_target(target).is_none() {
        return InsertOutcome::no("目标不在前台，已放弃模拟键入");
    }

    // 光标移到末尾
    typing::tap_vk(VK_END);
    thread::sleep(Duration::from_millis(20));

    let total = text.encode_utf16().count();
    let mut typed = 0usize;

    for unit in text.encode_utf16() {
        if !validity.active() || focused_target(target).is_none() {
            return InsertOutcome::no(format!("焦点中途改变，已停止（{typed}/{total}）"));
        }

        if !typing::send_unicode(unit) {
            return InsertOutcome::no(format!("键入被系统拒绝（{typed}/{total}）"));
        }

        typed += 1;

        if !delay.is_zero() && typed < total {
            thread::sleep(delay);
        }
    }

    info!("已模拟键入 {typed} 个字符（MSAA）");

    InsertOutcome::yes("已逐字填入")
}

/// 把前台窗口里所有 Chromium 渲染窗口找出来（通常只有一个）。
fn find_render_widgets(top: HWND) -> Vec<HWND> {
    struct Search {
        widgets: Vec<HWND>,
    }

    unsafe extern "system" fn callback(hwnd: HWND, lparam: LPARAM) -> windows::core::BOOL {
        let search = unsafe { &mut *(lparam.0 as *mut Search) };

        if search.widgets.len() >= 8 {
            return windows::core::BOOL(0);
        }

        if interop::class_name(hwnd).as_deref() == Some(RENDER_WIDGET_CLASS) {
            search.widgets.push(hwnd);
        }

        windows::core::BOOL(1)
    }

    let mut search = Search {
        widgets: Vec::new(),
    };

    unsafe {
        let _ = EnumChildWindows(
            Some(top),
            Some(callback),
            LPARAM(&mut search as *mut Search as isize),
        );
    }

    search.widgets
}

/// 取窗口的 MSAA 根对象（`OBJID_CLIENT`）。第一次调用会触发 CEF 建立无障碍树。
fn root_accessible(hwnd: HWND) -> Option<IAccessible> {
    let mut raw: *mut c_void = std::ptr::null_mut();

    unsafe {
        AccessibleObjectFromWindow(hwnd, OBJID_CLIENT.0 as u32, &IAccessible::IID, &mut raw)
            .ok()?;
    }

    if raw.is_null() {
        return None;
    }

    Some(unsafe { IAccessible::from_raw(raw) })
}

/// 读当前焦点，并取它的角色、状态与屏幕矩形。
fn read_text_focus(root: &IAccessible) -> Option<TextFocus> {
    let node = read_focus(root)?;
    let child = child_variant(node.child);

    let mut role_variant = unsafe { node.accessible.get_accRole(&child) }.ok()?;
    let role = variant_int(&role_variant).map(|value| value as u32);
    clear_variant(&mut role_variant);
    let role = role?;

    if role != ROLE_SYSTEM_TEXT {
        return None;
    }

    let mut state_variant = unsafe { node.accessible.get_accState(&child) }.ok()?;
    let state = variant_int(&state_variant).map(|value| value as u32);
    clear_variant(&mut state_variant);
    let state = state?;

    let mut left = 0i32;
    let mut top = 0i32;
    let mut width = 0i32;
    let mut height = 0i32;

    unsafe {
        node.accessible
            .accLocation(&mut left, &mut top, &mut width, &mut height, &child)
    }
    .ok()?;

    if width <= 0 || height <= 0 {
        return None;
    }

    let rect = PixelRect::new(left, top, left + width, top + height);

    Some(TextFocus {
        node,
        role,
        state,
        rect,
    })
}

/// 读输入框当前值（`None` 表示读不到）。
fn read_value(text: &TextFocus) -> Option<String> {
    let child = child_variant(text.node.child);
    let value = unsafe { text.node.accessible.get_accValue(&child) }.ok()?;

    Some(value.to_string())
}

/// `accFocus` 返回一个 VARIANT：对象（IDispatch）或子节点 ID（VT_I4）。
fn read_focus(root: &IAccessible) -> Option<FocusNode> {
    let mut variant = match unsafe { root.accFocus() } {
        Ok(variant) => variant,
        Err(error) => {
            debug!("MSAA accFocus 失败：{error}");
            return None;
        }
    };

    let focus = focus_from_variant(root, &variant);
    clear_variant(&mut variant);
    focus
}

fn focus_from_variant(root: &IAccessible, variant: &VARIANT) -> Option<FocusNode> {
    unsafe {
        let inner: &VARIANT_0_0 = &variant.Anonymous.Anonymous;

        if inner.vt == VT_I4 || inner.vt == VT_I2 {
            let child = variant_int(variant).unwrap_or(0);

            return Some(FocusNode {
                accessible: root.clone(),
                child,
            });
        }
    }

    let accessible = accessible_from_variant(variant)?;

    Some(FocusNode {
        accessible,
        child: 0,
    })
}

/// 从 VARIANT 里取出 COM 对象并查询成 `IAccessible`。
fn accessible_from_variant(variant: &VARIANT) -> Option<IAccessible> {
    unsafe {
        let inner: &VARIANT_0_0 = &variant.Anonymous.Anonymous;

        match inner.vt {
            VT_DISPATCH => {
                let slot: &Option<IDispatch> = &inner.Anonymous.pdispVal;
                let dispatch = slot.as_ref()?.clone();

                dispatch.cast::<IAccessible>().ok()
            }
            VT_UNKNOWN => {
                let slot: &Option<IUnknown> = &inner.Anonymous.punkVal;
                let unknown = slot.as_ref()?.clone();

                unknown.cast::<IAccessible>().ok()
            }
            _ => None,
        }
    }
}

/// 读整型 VARIANT（角色、状态）。
fn variant_int(variant: &VARIANT) -> Option<i32> {
    unsafe {
        let inner: &VARIANT_0_0 = &variant.Anonymous.Anonymous;

        match inner.vt {
            VT_I4 => Some(inner.Anonymous.lVal),
            VT_I2 => Some(i32::from(inner.Anonymous.iVal)),
            _ => None,
        }
    }
}

/// 造一个整型 VARIANT（`CHILDID_SELF` 是 0）。
fn child_variant(child: i32) -> VARIANT {
    let mut variant = VARIANT::default();

    unsafe {
        let inner: &mut VARIANT_0_0 = &mut variant.Anonymous.Anonymous;
        inner.vt = VT_I4;
        inner.Anonymous.lVal = child;
    }

    variant
}

fn clear_variant(variant: &mut VARIANT) {
    unsafe {
        let _ = VariantClear(variant);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn 只有获得焦点的可见可写文本控件算可写() {
        // 实测网易云搜索框：FOCUSED | FOCUSABLE | HASPOPUP
        assert!(is_editable_text(ROLE_SYSTEM_TEXT, 0x4010_0004));
        assert!(!is_editable_text(ROLE_SYSTEM_TEXT, 0x0010_0000)); // 没有焦点
        assert!(!is_editable_text(
            ROLE_SYSTEM_TEXT,
            0x4010_0004 | STATE_SYSTEM_READONLY
        ));
        assert!(!is_editable_text(
            ROLE_SYSTEM_TEXT,
            0x4010_0004 | STATE_SYSTEM_OFFSCREEN
        ));
        assert!(!is_editable_text(ROLE_SYSTEM_TEXT + 1, 0x4010_0004)); // 不是文本控件
    }

    #[test]
    fn 密码框仍可作为手动目标但受保护() {
        let state = 0x4010_0004 | STATE_SYSTEM_PROTECTED;
        assert!(is_editable_text(ROLE_SYSTEM_TEXT, state));

        let variant = child_variant(0);
        assert_eq!(variant_int(&variant), Some(0));
        assert_eq!(variant_int(&child_variant(7)), Some(7));
    }

    #[test]
    fn 字段身份忽略宽度变化但识别位置变化() {
        let narrow = FieldKey::from_rect(PixelRect::new(100, 200, 300, 260));
        let wide = FieldKey::from_rect(PixelRect::new(100, 200, 500, 260));
        let other = FieldKey::from_rect(PixelRect::new(100, 280, 300, 340));
        let moved = FieldKey::from_rect(PixelRect::new(120, 200, 320, 260));

        assert_eq!(narrow, wide);
        assert_ne!(narrow, other);
        assert_ne!(narrow, moved);
    }

    #[test]
    fn 变体读写与清理() {
        let mut variant = child_variant(42);
        assert_eq!(variant_int(&variant), Some(42));

        clear_variant(&mut variant);
        assert_eq!(variant_int(&variant), None);
    }
}
