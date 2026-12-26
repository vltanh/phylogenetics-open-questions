module
public import StarGuard.Defs
import Mathlib.Tactic.Linarith
public section
namespace StarGuard

theorem attained {A} (s : Score A) (x y : List A) : Align s x y (dist s x y) := by
  induction x,y using dist.induct with
  | case1 => rw [dist]; exact .nil
  | case2 a xs ih => rw [dist]; exact .del a ih
  | case3 b ys ih => rw [dist]; exact .ins b ih
  | case4 a xs b ys ih₁ ih₂ ih₃ =>
    rw [dist]
    rcases le_total (s.cost (some a) (some b) + dist s xs ys) _ with h | h
    · rw [min_eq_left h]; exact .both a b ih₁
    · rw [min_eq_right h]
      rcases le_total (s.cost (some a) none + dist s xs (b::ys)) _ with h' | h'
      · rw [min_eq_left h']; exact .del a ih₂
      · rw [min_eq_right h']; exact .ins b ih₃

theorem least {A} {s : Score A} {x y v} (h : Align s x y v) : dist s x y ≤ v := by
  induction h with
  | nil => simp [dist]
  | @del x y c a _ ih =>
    cases y with
    | nil => rw [dist]; exact add_le_add_right ih _
    | cons b ys => rw [dist]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (add_le_add_right ih _))
  | @ins x y c b _ ih =>
    cases x with
    | nil => rw [dist]; exact add_le_add_right ih _
    | cons a xs => rw [dist]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (add_le_add_right ih _))
  | both a b _ ih => rw [dist]; exact (min_le_left _ _).trans (add_le_add_right ih _)

private theorem flip {A} {s : Score A} {x y c} (h : Align s x y c) : Align s y x c := by
  induction h with
  | nil => exact .nil
  | del a _ ih => rw [s.symm]; exact .ins a ih
  | ins a _ ih => rw [s.symm]; exact .del a ih
  | both a b _ ih => rw [s.symm]; exact .both b a ih

theorem symmetric {A} (s : Score A) (x y : List A) : dist s x y = dist s y x := by
  exact le_antisymm (least (flip (attained s y x))) (least (flip (attained s x y)))

private theorem composeAux {A} {s : Score A} {x y z : List A} {p q : ℝ}
    (n : Nat) (bound : x.length + y.length + z.length ≤ n)
    (h : Align s x y p) (j : Align s y z q) : ∃ c ≤ p + q, Align s x z c := by
  induction n generalizing x y z p q with
  | zero =>
    have x0 : x = [] := List.length_eq_zero_iff.mp (by omega)
    have y0 : y = [] := List.length_eq_zero_iff.mp (by omega)
    have z0 : z = [] := List.length_eq_zero_iff.mp (by omega)
    subst x; subst y; subst z
    cases h; cases j
    exact ⟨0,by simp, .nil⟩
  | succ n ih =>
    cases h with
    | nil => exact ⟨_,by simp,j⟩
    | del a h =>
      obtain ⟨_,hc,r⟩ := ih (by simp_all; omega) h j
      exact ⟨_,by linarith, .del a r⟩
    | ins b h =>
      cases j with
      | del _ j =>
        obtain ⟨_,hc,r⟩ := ih (by simp_all; omega) h j
        exact ⟨_,by linarith [s.nonneg none (some b), s.nonneg (some b) none], r⟩
      | ins c j =>
        obtain ⟨_,hc,r⟩ := ih (by simp_all; omega) (.ins b h) j
        exact ⟨_,by linarith, .ins c r⟩
      | both _ c j =>
        obtain ⟨_,hc,r⟩ := ih (by simp_all; omega) h j
        exact ⟨_,by linarith [s.triangle none (some b) (some c)], .ins c r⟩
    | both a b h =>
      cases j with
      | del _ j =>
        obtain ⟨_,hc,r⟩ := ih (by simp_all; omega) h j
        exact ⟨_,by linarith [s.triangle (some a) (some b) none], .del a r⟩
      | ins c j =>
        obtain ⟨_,hc,r⟩ := ih (by simp_all; omega) (.both a b h) j
        exact ⟨_,by linarith, .ins c r⟩
      | both _ c j =>
        obtain ⟨_,hc,r⟩ := ih (by simp_all; omega) h j
        exact ⟨_,by linarith [s.triangle (some a) (some b) (some c)], .both a c r⟩

theorem triangle {A} (s : Score A) (x y z : List A) :
    dist s x z ≤ dist s x y + dist s y z := by
  obtain ⟨_,h,l⟩ := composeAux _ (le_refl _) (attained s x y) (attained s y z)
  exact (least l).trans h

theorem nonnegative {A} (s : Score A) (x y : List A) : 0 ≤ dist s x y := by
  have nonneg {x y v} (h : Align s x y v) : 0 ≤ v := by
    induction h with
    | nil => exact le_refl _
    | del _ _ ih | ins _ _ ih | both _ _ _ ih => exact add_nonneg (s.nonneg _ _) ih
  exact nonneg (attained s x y)

end StarGuard
