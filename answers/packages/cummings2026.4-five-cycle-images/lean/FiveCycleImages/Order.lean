module

public import FiveCycleImages.PhysicalDefs

@[expose] public noncomputable section

namespace FiveCycleImages


/-- The crossing resolution is strictly least in an interior mixture of the two other trees. -/
theorem crossing_minimum (t x y : ℝ) (ht : unit t) (hx : unit x) (hy : unit y) :
    let c := t*x/3+(1-t)*y/3
    c < t*(1-2*x/3)+(1-t)*y/3 ∧ c < t*x/3+(1-t)*(1-2*y/3) := by
  intro c
  have h1 := mul_pos ht.1 (sub_pos.mpr hx.2)
  have h2 := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hy.2)
  unfold c
  constructor <;> linarith

/-- A unique strict minimum rules out any pair of tied minima for the same omitted label. -/
theorem unique_hybrid {A : Type*} (prob : A → Fin 3 → ℝ) (a b : A)
    (hu : ∀ x, x ≠ a → ∃ i, ∀ j, j ≠ i → prob x i < prob x j)
    (ht : ∃ i k, i ≠ k ∧ (∀ j, prob b i ≤ prob b j) ∧ (∀ j, prob b k ≤ prob b j)) :
    b = a := by
  by_contra h
  obtain ⟨m,hm⟩ := hu b h
  obtain ⟨i,k,hne,hi,hk⟩ := ht
  by_cases he : i = m
  · exact (hm k (by rwa [← he, ne_comm])).not_ge (hk m)
  exact (hm i he).not_ge (hi m)

private lemma middle_forced (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x y z : ℝ) (h : y < x ∧ y < z) (hw : weakCrossing a b c x y z) : middle a b c := by
  have h1 : ¬middle b a c := fun hh => h.1.not_ge (hw.1 hh)
  have h2 : ¬middle a c b := fun hh => h.2.not_ge (hw.2 hh)
  unfold middle at *
  omega

/-- Crossing minima on BCD and CDE fix the order up to reversal, even against weak ties. -/
theorem order_unique (b c d e : Fin 4)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (x y z X Y Z : ℝ) (h1 : y < x ∧ y < z) (h2 : Y < X ∧ Y < Z)
    (hw : weakCrossing b c d x y z) (hw' : weakCrossing c d e X Y Z) :
    (b = 0 ∧ c = 1 ∧ d = 2 ∧ e = 3) ∨ (b = 3 ∧ c = 2 ∧ d = 1 ∧ e = 0) := by
  have h := middle_forced b c d hbc hcd hbd x y z h1 hw
  have h' := middle_forced c d e hcd hde hce X Y Z h2 hw'
  unfold middle at h h'
  omega

end FiveCycleImages
