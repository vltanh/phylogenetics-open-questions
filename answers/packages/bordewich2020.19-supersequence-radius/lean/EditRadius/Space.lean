module

public import EditRadius.Lists
public import EditRadius.EligibleCount

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem label_bound (W : Word) (r : ℕ) (K : Finset ℕ) :
    (labels W r K).card ≤ K.card * (2*(2*endMargin r+1)+1) := by
  sorry

theorem template_bound (W : Word) (r : ℕ) (K A : Finset ℕ) (hk : K.card ≤ segmentBound r) :
    (listsOf (slotsOf W r K A) r).card ≤ templateBound r A.card := by
  sorry

theorem mobile_label {W : Word} {r : ℕ} {K : Finset ℕ} {k : ℕ} (hk : k ∈ K) :
    (true,k) ∈ labels W r K := by
  sorry

theorem fixed_label {W : Word} {r : ℕ} {K : Finset ℕ} {k x y : ℕ} (hk : k ∈ K)
    (hy : y = edge W r k ∨ y = edge W r (k+1))
    (lo : x ≤ y+endMargin r) (hi : y ≤ x+endMargin r) :
    (false,x) ∈ labels W r K := by
  sorry

end EditRadius
