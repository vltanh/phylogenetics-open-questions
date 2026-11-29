module
public import CladeIdeal.Main
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace CladeIdeal
open MvPolynomial
noncomputable section

/-- Polynomial invariants can equivalently be tested on all strictly positive,
finite transformed edge lengths. Rational points already determine the ideal. -/
def AdmissibleInvariant (f : P25) : Prop :=
  ∀ t : Fin 3 → ℚ, (∀ i, 0 < t i ∧ t i < 1) → eval t (cladeParam f) = 0

theorem admissible_invariant_iff (f : P25) :
    AdmissibleInvariant f ↔ f ∈ cladeIdeal := by
  rw [← full_clade_ideal]
  change AdmissibleInvariant f ↔ cladeParam f = 0
  constructor
  · intro h
    apply MvPolynomial.funext_set (fun _ : Fin 3 => Set.Ioo (0 : ℚ) 1)
      (fun _ => Set.Ioo_infinite (by norm_num))
    intro t ht
    simpa using h t (fun i => ht i (Set.mem_univ i))
  · intro h t _
    simp [h]

end
end CladeIdeal
