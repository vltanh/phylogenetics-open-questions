module

public import EditNormalization.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace EditNormalization
variable {α : Type*} {w : Costs} {τ : α → α → ℝ}

namespace Basic

theorem refl (x : List α) : Basic w x x 0 := by
  induction x with
  | nil => exact .nil
  | cons a x ih => exact .keep a ih

theorem nonnegative (hw : w.Nonnegative) {x y : List α} {c : ℝ}
    (h : Basic w x y c) : 0 ≤ c := by
  induction h with
  | nil => exact le_rfl
  | keep a h ih => exact ih
  | sub a b h ih => exact add_nonneg hw.2.2 ih
  | del a h ih => exact add_nonneg hw.2.1 ih
  | ins b h ih => exact add_nonneg hw.1 ih

theorem prepend (l : List α) {x y : List α} {c : ℝ} (h : Basic w x y c) :
    Basic w (l ++ x) (l ++ y) c := by
  induction l with
  | nil => exact h
  | cons a l ih => exact .keep a ih

theorem suffix (r : List α) {x y : List α} {c : ℝ} (h : Basic w x y c) :
    Basic w (x ++ r) (y ++ r) c := by
  induction h with
  | nil => exact refl r
  | keep a h ih => exact .keep a ih
  | sub a b h ih => exact .sub a b ih
  | del a h ih => exact .del a ih
  | ins b h ih => exact .ins b ih

theorem context (l r : List α) {x y : List α} {c : ℝ} (h : Basic w x y c) :
    Basic w (l ++ x ++ r) (l ++ y ++ r) c := by
  simpa only [List.append_assoc] using prepend l (suffix r h)

/-- Composition of ordinary alignments by deleting middle-only letters and merging
substitutions. It neither assumes nor invokes an edit-distance triangle inequality. -/
theorem compose (hw : w.Nonnegative) {x y z : List α} {p q : ℝ}
    (hxy : Basic w x y p) (hyz : Basic w y z q) :
    ∃ r, Basic w x z r ∧ r ≤ p + q := by
  cases hxy with
  | nil => exact ⟨q, hyz, by simp⟩
  | @del a x y p hxy =>
      obtain ⟨r, h, hr⟩ := compose hw hxy hyz
      exact ⟨w.deletion + r, .del a h, by linarith⟩
  | @keep a x y p hxy =>
      cases hyz with
      | keep _ hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨r, .keep a h, hr⟩
      | sub _ b hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨w.substitution + r, .sub a b h, by linarith⟩
      | del _ hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨w.deletion + r, .del a h, by linarith⟩
      | ins b hyz =>
          obtain ⟨r, h, hr⟩ := compose hw (.keep a hxy) hyz
          exact ⟨w.insertion + r, .ins b h, by linarith⟩
  | @sub a b x y p hxy =>
      cases hyz with
      | keep _ hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨w.substitution + r, .sub a b h, by linarith⟩
      | sub _ c hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨w.substitution + r, .sub a c h, by linarith [hw.2.2]⟩
      | del _ hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨w.deletion + r, .del a h, by linarith [hw.2.2]⟩
      | ins c hyz =>
          obtain ⟨r, h, hr⟩ := compose hw (.sub a b hxy) hyz
          exact ⟨w.insertion + r, .ins c h, by linarith⟩
  | @ins b x y p hxy =>
      cases hyz with
      | keep _ hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨w.insertion + r, .ins b h, by linarith⟩
      | sub _ c hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨w.insertion + r, .ins c h, by linarith [hw.2.2]⟩
      | del _ hyz =>
          obtain ⟨r, h, hr⟩ := compose hw hxy hyz
          exact ⟨r, h, by linarith [hw.1, hw.2.1]⟩
      | ins c hyz =>
          obtain ⟨r, h, hr⟩ := compose hw (.ins b hxy) hyz
          exact ⟨w.insertion + r, .ins c h, by linarith⟩
termination_by x.length + y.length + z.length

end Basic
end EditNormalization
