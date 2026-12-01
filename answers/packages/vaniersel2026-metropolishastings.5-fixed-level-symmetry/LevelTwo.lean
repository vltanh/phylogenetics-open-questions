module

public import SymmetryFrequency
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace SymmetryFrequency.LevelTwo

/-- On a skeleton with j binary vertices, choose one of the 18 labelled two-port heads
independently at each. Index zero denotes the unique crossed cherry. -/
def crosses {j : ℕ} (f : Fin j → Fin 18) : ℕ := (Finset.univ.filter (fun i => f i = 0)).card

theorem skeleton_enumerator {R : Type*} [CommSemiring R] (u : R) (j : ℕ) :
    ∑ f : Fin j → Fin 18, u ^ crosses f = (u + 17)^j := by
  classical
  have oneHead : (∑ a : Fin 18, if a = 0 then u else 1) = u + 17 := by
    rw [Fin.sum_univ_succ]
    simp
  calc
    _ = ∑ f : Fin j → Fin 18, ∏ i, (if f i = 0 then u else 1) := by
      apply Finset.sum_congr rfl
      intro f _
      simp [crosses, ← Finset.prod_filter]
    _ = ∏ _i : Fin j, ∑ a : Fin 18, if a = 0 then u else 1 :=
      (Fintype.prod_sum (fun (_ : Fin j) (a : Fin 18) => if a = 0 then u else 1)).symm
    _ = _ := by simp [oneHead]

/-- Therefore the entire rank distribution on this skeleton is binomial. -/
theorem skeleton_count (j r : ℕ) :
    (Finset.univ.filter (fun f : Fin j → Fin 18 => crosses f = r)).card =
      j.choose r * 17^(j-r) := by
  classical
  have e := congrArg (fun p : Polynomial ℕ => p.coeff r)
    (skeleton_enumerator (Polynomial.X : Polynomial ℕ) j)
  change (∑ f : Fin j → Fin 18, Polynomial.X ^ crosses f : Polynomial ℕ).coeff r =
    ((Polynomial.X + Polynomial.C 17 : Polynomial ℕ)^j).coeff r at e
  rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_X_add_C_pow] at e
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at e
  simpa only [@eq_comm _ r, Finset.sum_boole, Nat.cast_id, mul_comm] using e

end SymmetryFrequency.LevelTwo
