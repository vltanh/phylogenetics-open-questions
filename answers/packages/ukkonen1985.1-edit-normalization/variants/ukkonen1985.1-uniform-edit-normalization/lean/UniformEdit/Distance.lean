module

public import UniformEdit.Alignment
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Cases

@[expose] public section

namespace UniformEdit

variable {α : Type*} {w : Costs}

theorem Restricted.nonnegative (hw : w.Nonnegative) (h : Restricted w x y c) : 0 ≤ c := by
  rcases hw with ⟨hi, hd, hs, ht⟩
  induction h with
  | nil => exact le_rfl
  | keep a h ih => exact ih
  | delete a h ih => exact add_nonneg hd ih
  | insert a h ih => exact add_nonneg hi ih
  | substitute a b h ih => exact add_nonneg hs ih
  | transpose a b h ih => exact add_nonneg ht ih

theorem Script.nonnegative (hw : w.Nonnegative) (h : Script w x y c) : 0 ≤ c := by
  rcases hw with ⟨hi, hd, hs, ht⟩
  induction h with
  | refl x => exact le_rfl
  | delete p a h ih => exact add_nonneg hd ih
  | insert p a h ih => exact add_nonneg hi ih
  | substitute p a b h ih => exact add_nonneg hs ih
  | transpose p a b h ih => exact add_nonneg ht ih

theorem Restricted.exists_cost (x y : List α) : ∃ c, Restricted w x y c := by
  induction x with
  | nil =>
    induction y with
    | nil => exact ⟨0, .nil⟩
    | cons a y ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨w.insert + c, .insert a hc⟩
  | cons a x ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨w.delete + c, .delete a hc⟩

theorem Script.prefix (p : List α) (h : Script w x y c) :
    Script w (p ++ x) (p ++ y) c := by
  induction h with
  | refl x => exact .refl _
  | delete q a h ih => simpa [List.append_assoc] using Script.delete (p ++ q) a (by simpa [List.append_assoc] using ih)
  | insert q a h ih => simpa [List.append_assoc] using Script.insert (p ++ q) a (by simpa [List.append_assoc] using ih)
  | substitute q a b h ih => simpa [List.append_assoc] using Script.substitute (p ++ q) a b (by simpa [List.append_assoc] using ih)
  | transpose q a b h ih => simpa [List.append_assoc] using Script.transpose (p ++ q) a b (by simpa [List.append_assoc] using ih)

theorem Restricted.toScript (h : Restricted w (x : List α) y c) : Script w x y c := by
  induction h with
  | nil => exact .refl []
  | keep a h ih => simpa using ih.prefix [a]
  | delete a h ih => simpa using Script.delete [] a ih
  | insert a h ih => simpa using Script.insert [] a (ih.prefix [a])
  | substitute a b h ih => simpa using Script.substitute [] a b (ih.prefix [b])
  | transpose a b h ih => simpa using Script.transpose [] a b (ih.prefix [b, a])

theorem restrictedDistance_le (hw : w.Nonnegative) (h : Restricted w x y c) :
    restrictedDistance w x y ≤ c :=
  csInf_le ⟨0, fun _ hc => hc.nonnegative hw⟩ h

theorem unrestrictedDistance_le (hw : w.Nonnegative) (h : Script w x y c) :
    unrestrictedDistance w x y ≤ c :=
  csInf_le ⟨0, fun _ hc => hc.nonnegative hw⟩ h

theorem unrestricted_le_restricted (hw : w.Nonnegative) (x y : List α) :
    unrestrictedDistance w x y ≤ restrictedDistance w x y := by
  obtain ⟨c, hc⟩ := Restricted.exists_cost (w := w) x y
  apply le_csInf ⟨c, hc⟩
  intro d hd
  exact unrestrictedDistance_le hw hd.toScript

theorem distances_equal_of_normalizable (hw : w.Nonnegative) (hn : Normalizable α w)
    (x y : List α) : restrictedDistance w x y = unrestrictedDistance w x y := by
  apply le_antisymm _ (unrestricted_le_restricted hw x y)
  obtain ⟨c, hc⟩ := Restricted.exists_cost (w := w) x y
  apply le_csInf ⟨c, hc.toScript⟩
  intro d hd
  obtain ⟨e, he, hed⟩ := hn x y d hd
  exact (restrictedDistance_le hw he).trans hed

/-- Every restricted alignment of the separating three-letter example has
at least the cost of two substitutions or of a deletion and insertion,
in addition to the compulsory insertion. -/
theorem witness_lower_bound (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Restricted w [a, b] [b, c, a] d) :
    min (2 * w.substitute) (w.insert + w.delete) + w.insert ≤ d := by
  rcases hw with ⟨hi, hd, hs, ht⟩
  cases_type* Restricted <;> simp_all <;>
    linarith [min_le_left (2 * w.substitute) (w.insert + w.delete),
      min_le_right (2 * w.substitute) (w.insert + w.delete)]

theorem witness_script (a b c : α) :
    Script w [a, b] [b, c, a] (w.transpose + w.insert) := by
  have h : Script w [b, a] [b, c, a] w.insert := by
    simpa using Script.insert [b] c (Script.refl (w := w) [b, c, a])
  simpa using Script.transpose [] a b h

theorem witness_strict_gap (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : w.transpose < min (2 * w.substitute) (w.insert + w.delete)) :
    unrestrictedDistance w [a, b] [b, c, a] < restrictedDistance w [a, b] [b, c, a] := by
  have hu := unrestrictedDistance_le hw (witness_script (w := w) a b c)
  have hl : min (2 * w.substitute) (w.insert + w.delete) + w.insert ≤
      restrictedDistance w [a, b] [b, c, a] := by
    obtain ⟨d, hd⟩ := Restricted.exists_cost (w := w) [a, b] [b, c, a]
    apply le_csInf ⟨d, hd⟩
    intro e he
    exact witness_lower_bound hw a b c hab hac hbc he
  linarith

theorem uniform_cost_characterization (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∀ (x y : List α), restrictedDistance w x y = unrestrictedDistance w x y) ↔
      min (2 * w.substitute) (w.insert + w.delete) ≤ w.transpose := by
  constructor
  · intro heq
    by_contra hT
    have hgap := witness_strict_gap hw a b c hab hac hbc (lt_of_not_ge hT)
    rw [heq] at hgap
    exact (lt_irrefl _ hgap)
  · intro hT
    exact distances_equal_of_normalizable hw (normalizable_of_threshold hw hT)

end UniformEdit
