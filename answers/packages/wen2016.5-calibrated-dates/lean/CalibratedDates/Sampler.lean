module

public import CalibratedDates.BayesDefs

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

variable {I C : Type*} [Fintype I] [Fintype C]
variable {ρ π : C → ℝ} {a : C → I → ℕ → ℝ}

theorem metropolis {u : C → ℝ} {q : C → C → ℝ} (h : ∀ x, 0 < u x) (hq : Proposal q) :
    Proposal (move u q) ∧ (∀ x y, u x * move u q x y = u y * move u q y x) ∧
      ∀ y, ∑ x, u x * move u q x y = u y := by
  have ha (x y : C) : accepted u q x y ∈ Set.Icc 0 (q x y) := by
    refine ⟨div_nonneg (le_min (mul_nonneg (h x).le (hq.1 x y))
      (mul_nonneg (h y).le (hq.1 y x))) (h x).le, ?_⟩
    rw [accepted,div_le_iff₀ (h x),mul_comm (q x y)]
    exact min_le_left _ _
  have hm : Proposal (move u q) := by
    refine ⟨fun x y => add_nonneg (ha x y).1 ?_,fun x => ?_⟩
    · split
      · exact sub_nonneg.mpr ((sum_le_sum (fun y _ => (ha x y).2)).trans_eq (hq.2 x))
      · exact le_rfl
    · simp [move,sum_add_distrib]
  have hb (x y : C) : u x * move u q x y = u y * move u q y x := by
    by_cases hxy : y = x
    · rw [hxy]
    simp only [move,ite_eq_right hxy,ite_eq_right (Ne.symm hxy),add_zero,
      accepted,mul_div_cancel₀ _ (h x).ne',mul_div_cancel₀ _ (h y).ne']
    exact min_comm _ _
  refine ⟨hm,hb,fun y => ?_⟩
  simp_rw [fun x => hb x y]
  rw [← mul_sum,hm.2,mul_one]

end CalibratedDates
