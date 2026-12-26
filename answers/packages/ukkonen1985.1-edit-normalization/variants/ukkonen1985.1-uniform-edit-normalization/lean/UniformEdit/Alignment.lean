module

public import UniformEdit.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace UniformEdit

variable {α : Type*} {w : Costs}

theorem Alignment.refl (x : List α) : Alignment w x x 0 := by
  induction x with
  | nil => exact .nil
  | cons a x ih => exact .keep a ih

theorem Alignment.prefix (p : List α) (h : Alignment w x y c) :
    Alignment w (p ++ x) (p ++ y) c := by
  induction p with
  | nil => exact h
  | cons a p ih => exact .keep a ih

theorem Alignment.toRestricted (h : Alignment w x y c) : Restricted w x y c := by
  induction h with
  | nil => exact .nil
  | keep a h ih => exact .keep a ih
  | delete a h ih => exact .delete a ih
  | insert a h ih => exact .insert a ih
  | substitute a b h ih => exact .substitute a b ih

set_option maxHeartbeats 800000 in
/-- Composition is proved on actual alignment derivations, including all indel cases. -/
theorem Alignment.compose (hw : w.Nonnegative)
    (h : Alignment w (x : List α) y c) (k : Alignment w y z d) :
    ∃ e, Alignment w x z e ∧ e ≤ c + d := by
  rcases hw with ⟨hi, hd, hs, ht⟩
  cases h with
  | nil => exact ⟨d, k, by simp⟩
  | @delete x y c a h =>
    obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
    exact ⟨w.delete + e, .delete a he, by linarith⟩
  | @insert x y c a h =>
    cases k with
    | @keep _ z d _ k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨w.insert + e, .insert a he, by linarith⟩
    | @delete _ z d _ k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨e, he, by linarith⟩
    | @insert _ z d b k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ (.insert a h) k
      exact ⟨w.insert + e, .insert b he, by linarith⟩
    | @substitute _ z d _ b k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨w.insert + e, .insert b he, by linarith⟩
  | @keep x y c a h =>
    cases k with
    | @keep _ z d _ k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨e, .keep a he, hle⟩
    | @delete _ z d _ k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨w.delete + e, .delete a he, by linarith⟩
    | @insert _ z d b k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ (.keep a h) k
      exact ⟨w.insert + e, .insert b he, by linarith⟩
    | @substitute _ z d _ b k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨w.substitute + e, .substitute a b he, by linarith⟩
  | @substitute x y c a b h =>
    cases k with
    | @keep _ z d _ k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨w.substitute + e, .substitute a b he, by linarith⟩
    | @delete _ z d _ k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨w.delete + e, .delete a he, by linarith⟩
    | @insert _ z d b' k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ (.substitute a b h) k
      exact ⟨w.insert + e, .insert b' he, by linarith⟩
    | @substitute _ z d _ b' k =>
      obtain ⟨e, he, hle⟩ := Alignment.compose ⟨hi, hd, hs, ht⟩ h k
      exact ⟨w.substitute + e, .substitute a b' he, by linarith⟩
termination_by x.length + y.length + z.length
decreasing_by all_goals simp_all only [List.length_cons, List.cons.injEq] <;> omega

theorem Script.normalize (hw : w.Nonnegative)
    (hT : min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose)
    (h : Script w (x : List α) y c) :
    ∃ d, Alignment w x y d ∧ d ≤ c := by
  induction h with
  | refl x => exact ⟨0, .refl x, le_rfl⟩
  | @delete x y c p a h ih =>
    obtain ⟨d, hd, hdc⟩ := ih
    have first : Alignment w (p ++ a :: x) (p ++ x) w.delete := by
      simpa using (Alignment.delete a (Alignment.refl (w := w) x)).prefix p
    obtain ⟨e, he, hle⟩ := first.compose hw hd
    exact ⟨e, he, by linarith⟩
  | @insert x y c p a h ih =>
    obtain ⟨d, hd, hdc⟩ := ih
    have first : Alignment w (p ++ x) (p ++ a :: x) w.insert := by
      simpa using (Alignment.insert a (Alignment.refl (w := w) x)).prefix p
    obtain ⟨e, he, hle⟩ := first.compose hw hd
    exact ⟨e, he, by linarith⟩
  | @substitute x y c p a b h ih =>
    obtain ⟨d, hd, hdc⟩ := ih
    have first : Alignment w (p ++ a :: x) (p ++ b :: x) w.substitute := by
      simpa using (Alignment.substitute a b (Alignment.refl (w := w) x)).prefix p
    obtain ⟨e, he, hle⟩ := first.compose hw hd
    exact ⟨e, he, by linarith⟩
  | @transpose x y c p a b h ih =>
    obtain ⟨d, hd, hdc⟩ := ih
    rcases le_total (2 * w.substitute) (w.insert + w.delete) with hle | hle
    · have h2 : 2 * w.substitute ≤ w.transpose := by simpa [min_eq_left hle] using hT
      have first : Alignment w (p ++ a :: b :: x) (p ++ b :: a :: x)
          (2 * w.substitute) := by
        simpa [two_mul] using (Alignment.substitute a b (Alignment.substitute b a
          (Alignment.refl (w := w) x))).prefix p
      obtain ⟨e, he, hec⟩ := first.compose hw hd
      exact ⟨e, he, by linarith⟩
    · have h2 : w.insert + w.delete ≤ w.transpose := by simpa [min_eq_right hle] using hT
      have first : Alignment w (p ++ a :: b :: x) (p ++ b :: a :: x)
          (w.insert + w.delete) := by
        simpa [add_comm] using (Alignment.delete a (Alignment.keep b (Alignment.insert a
          (Alignment.refl (w := w) x)))).prefix p
      obtain ⟨e, he, hec⟩ := first.compose hw hd
      exact ⟨e, he, by linarith⟩

theorem normalizable_of_threshold (hw : w.Nonnegative)
    (hT : min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose) :
    Normalizable α w := by
  intro x y c h
  obtain ⟨d, hd, hle⟩ := h.normalize hw hT
  exact ⟨d, hd.toRestricted, hle⟩

end UniformEdit
