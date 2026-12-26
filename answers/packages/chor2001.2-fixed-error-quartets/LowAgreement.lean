module

public import Mathlib.Tactic
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace QuartetThreshold

def agreements {h : ℕ} (a b : Fin h → Fin 3) :=
  (Finset.univ.filter (fun i => a i = b i)).card

theorem agreement_enumerator {R : Type*} [CommSemiring R] (u : R)
    {h : ℕ} (center : Fin h → Fin 3) :
    ∑ word : Fin h → Fin 3, u^(agreements center word) = (u+2)^h := by
  classical
  have sum3 (j : Fin 3) : (∑ k : Fin 3, if j = k then u else 1) = u+2 := by
    fin_cases j <;> simp [Fin.sum_univ_succ] <;> ring
  calc
    _ = ∑ w : Fin h → Fin 3, ∏ i, (if center i = w i then u else 1) := by
      apply Finset.sum_congr rfl
      intro w _
      simp [agreements, ← Finset.prod_filter]
    _ = ∏ i : Fin h, ∑ k : Fin 3, if center i = k then u else 1 :=
      (Fintype.prod_sum (fun i k => if center i = k then u else 1)).symm
    _ = _ := by simp [sum3]

theorem agreement_count {h : ℕ} (center : Fin h → Fin 3) (j : ℕ) :
    (Finset.univ.filter (fun w : Fin h → Fin 3 => agreements center w = j)).card =
      h.choose j * 2^(h-j) := by
  classical
  have e := congrArg (fun p : Polynomial ℕ => p.coeff j)
    (agreement_enumerator (Polynomial.X : Polynomial ℕ) center)
  change (∑ w : Fin h → Fin 3, Polynomial.X ^ agreements center w : Polynomial ℕ).coeff j =
    ((Polynomial.X + Polynomial.C 2 : Polynomial ℕ)^h).coeff j at e
  rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_X_add_C_pow] at e
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at e
  simpa only [@eq_comm _ j, Finset.sum_boole, Nat.cast_id, mul_comm] using e

/-- Finite union bound over every possible rank assignment on the padding block. -/
theorem exists_low_word {h : ℕ} {ι : Type*} (candidates : Finset ι)
    (views : ι → Fin h → Fin 3) (threshold : ℕ)
    (small : (∑ z ∈ candidates, (Finset.univ.filter (fun w : Fin h → Fin 3 =>
      threshold ≤ agreements (views z) w)).card) < 3^h) :
    ∃ w : Fin h → Fin 3, ∀ z ∈ candidates, agreements (views z) w < threshold := by
  classical
  let ball := fun z => Finset.univ.filter (fun w : Fin h → Fin 3 =>
    threshold ≤ agreements (views z) w)
  have bound : (candidates.biUnion ball).card < (Finset.univ : Finset (Fin h → Fin 3)).card := by
    apply lt_of_le_of_lt (Finset.card_biUnion_le)
    simpa [ball] using small
  have ne : candidates.biUnion ball ≠ Finset.univ := fun h => (ne_of_lt bound) (congrArg _ h)
  by_contra! cover
  apply ne
  ext w
  simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion]
  obtain ⟨z, hz, win⟩ := cover w
  exact ⟨z, hz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, win⟩⟩

end QuartetThreshold
