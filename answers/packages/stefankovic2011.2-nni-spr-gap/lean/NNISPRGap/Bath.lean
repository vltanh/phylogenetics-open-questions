module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 12** (`lem:drift`). Heat-bath transition and stationarity from the weighted block description. -/
theorem heat_chain {Ω : Type} [Fintype Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ}
    (hw : ∀ x, 0 < w x) (hk : blocks n k) :
    stochastic (heat w k) ∧ stationary (heat w k) (normalized w) := by
  have hrow : stochastic (heat w k) := by
    intro x
    constructor
    · intro y
      refine Finset.sum_nonneg fun B _ => ?_
      refine ite_nonneg (mul_nonneg (hk.1 B) ?_) le_rfl
      exact ite_nonneg (div_nonneg (hw y).le (Finset.sum_nonneg fun u _ => (hw u).le)) le_rfl
    · unfold heat
      rw [Finset.sum_comm, ← hk.2.1 x]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hx : x ∈ B
      · have hB : 0 < ∑ y ∈ B, w y := Finset.sum_pos (fun y _ => hw y) ⟨x, hx⟩
        simp [hx, ← Finset.mul_sum, mass, ← Finset.sum_div, hB.ne']
      · simp [hx]
  have balance (x y : Ω) :
      normalized w x * heat w k x y = normalized w y * heat w k y x := by
    unfold heat
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [normalized, mass, hx, hy]
    ring
  refine ⟨hrow, fun y => ?_⟩
  simp_rw [balance _ y]
  rw [← Finset.mul_sum, (hrow y).2, mul_one]

theorem normalized_pmf {Ω : Type} [Fintype Ω] {w : Distribution Ω}
    (hw : ∀ x, 0 < w x) (z : Ω) : pmf (normalized w) := by
  have htotal : 0 < ∑ y, w y :=
    Finset.sum_pos (fun y _ => hw y) ⟨z, Finset.mem_univ z⟩
  refine ⟨fun x => div_nonneg (hw x).le htotal.le, ?_⟩
  unfold normalized
  rw [← Finset.sum_div, div_self htotal.ne']

end NNISPRGap
