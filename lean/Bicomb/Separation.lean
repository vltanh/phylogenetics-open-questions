module

public import Bicomb.ProductLaw

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

/-- A uniformly chosen tip pair straddles a split of sizes i and j
with probability i*j divided by the number of pairs. -/
theorem pda_selection (x : Labels) (hx : 2 ≤ x.card) :
    let z := (2 : ℝ)^(x.card-2) * (x.card-2).factorial / oddProd (x.card-1)
    expect pdaLaw x (fun h => rootProduct x h / (x.card.choose 2 : ℝ)) = z ∧
    ∀ h, pdaLaw x h * (rootProduct x h / (x.card.choose 2 : ℝ)) = z * productLaw x h := by
  intro z
  have e (h : Hierarchy) :
      pdaLaw x h * (rootProduct x h / (x.card.choose 2 : ℝ)) = z * productLaw x h := by
    by_cases hb : Binary x h
    · have hbin : 0 < (x.card.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hx
      have hfac : 0 < ((x.card-2).factorial : ℝ) := by positivity
      have hp := oddProd_pos (x.card-1)
      unfold z
      rw [pda_value hb, productLaw, ite_eq_left hb, ite_eq_right (by omega : x.card ≠ 1),
        ← Nat.choose_mul_factorial_mul_factorial hx,
        show (2:ℝ)^x.card = 2^(x.card-2) * 2^2 by rw [← pow_add,Nat.sub_add_cancel hx]]
      norm_num [Nat.factorial]
      field_simp
      ring
    simp [pdaLaw,productLaw,hb]
  refine ⟨?_,e⟩
  have eq : (∑ h ∈ x.powerset.powerset, productLaw x h) = 1 := by
    simpa [mass] using (product_probability _ (Finset.card_pos.mp (by omega : 0 < x.card))).2.2
  rw [expect, Finset.sum_congr rfl (fun h _ => e h), ← Finset.mul_sum, eq, mul_one]

end Bicomb
