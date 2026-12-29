module
public import SplitHexagon.Patches

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
@[expose] public section
namespace SplitHexagon

theorem patch_metric :
    (∀ x y : V, distBits x y = 0 → x = y) ∧
    (∀ e ∈ links 7, ∀ c : Color,
      (labelBit c e.1 != labelBit c e.2.1) = (c == e.2.2)) ∧
    (∀ p : Patch, ∀ x y : V, live p x = true → live p y = true → x ≠ y →
      route p x y = true) := by
  decide +kernel

theorem patch_plane :
    (∀ a b : V, xy a = xy b → a = b) ∧
    (links 7).all (fun e =>
      (List.finRange 16).all (fun c =>
        c == e.1 || c == e.2.1 || avoids e.1 e.2.1 c) &&
      (links 7).all (fun f => e.1 == f.1 || e.1 == f.2.1 ||
        e.2.1 == f.1 || e.2.1 == f.2.1 || apart e.1 e.2.1 f.1 f.2.1)) = true := by
  decide +kernel

theorem patch_faces : ∀ p : Patch,
    (cells p).all (checksCell p) = true ∧
    (cells p).Nodup ∧ (links p).Nodup ∧
    (links p).all (fun e => (links 7).contains e && live p e.1 && live p e.2.1) = true ∧
    ((List.finRange 16).countP (live p)) = 13 + additions p ∧
    (cells p).length = 3 + additions p ∧
    (links p).length = 15 + 2 * additions p ∧
    ((links p).countP fun e => decide (countUses p e < 2)) = 13 ∧
    (links p).all (fun e => decide (e.2.2.val < 4) || countUses p e == 0) = true := by
  decide +kernel

theorem patch_distinct : ∀ p q : Patch, (∀ v : V, live p v = live q v) → p = q := by
  decide +kernel

end SplitHexagon
