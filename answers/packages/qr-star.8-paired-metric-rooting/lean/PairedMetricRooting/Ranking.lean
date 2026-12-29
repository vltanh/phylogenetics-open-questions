module
public import PairedMetricRooting.Tail
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory

theorem triplet_risk {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hN : 0 < N)
    (X : Fin 3 → Fin N → Ω → ℝ) (hm : ∀ k i, Measurable (X k i))
    (hi : ∀ k, iIndepFun (X k) μ)
    (hb : ∀ k i ω, X k i ω ∈ Set.Icc (0:ℝ) 1)
    (p q d : ℝ) (hp : ∀ i, p ≤ ∫ ω, X 0 i ω ∂μ)
    (hq : ∀ k, k ≠ 0 → ∀ i, ∫ ω, X k i ω ∂μ ≤ q)
    (hd : 0 < d) (gap_bound : d ≤ p-q)
    (score : Fin 3 → Ω → ℝ) (E : Set Ω)
    (low : ∀ ω ∈ E, ∑ i, X 0 i ω ≤ score 0 ω)
    (high : ∀ ω ∈ E, ∀ k, k ≠ 0 → score k ω ≤ ∑ i, X k i ω) :
    μ.real {ω | ∃ k, k ≠ 0 ∧ score 0 ω ≤ score k ω} ≤
      μ.real Eᶜ + 3 * Real.exp (-(N:ℝ) * d^2 / 2) := by
  let bad (k : Fin 3) : Set Ω :=
    if k = 0 then {ω | ∑ i, X 0 i ω ≤ (N:ℝ) * (p - d/2)}
    else {ω | (N:ℝ) * (q + d/2) ≤ ∑ i, X k i ω}
  have tail (k : Fin 3) : μ.real (bad k) ≤ Real.exp (-(N:ℝ) * d^2 / 2) := by
    unfold bad
    split
    · exact lower_frequency μ hN _ (hm 0) (hi 0) (hb 0) p d hp hd.le
    · next ne => exact upper_frequency μ hN _ (hm k) (hi k) (hb k) q d (hq k ne) hd.le
  have sub : {ω | ∃ k, k ≠ 0 ∧ score 0 ω ≤ score k ω} ⊆ Eᶜ ∪ ⋃ k, bad k := by
    rintro ω ⟨k,ne,fail⟩
    by_cases hE : ω ∈ E
    · right
      by_cases weak : ∑ i, X 0 i ω ≤ (N:ℝ) * (p - d/2)
      · exact Set.mem_iUnion.mpr ⟨0,by simpa [bad] using weak⟩
      · refine Set.mem_iUnion.mpr ⟨k,?_⟩
        rw [show bad k = _ from ite_eq_right ne]
        have gap : (N:ℝ) * (q + d/2) ≤ (N:ℝ) * (p - d/2) :=
          mul_le_mul_of_nonneg_left (by linarith only [gap_bound]) (by positivity)
        exact gap.trans ((le_of_not_ge weak).trans
          ((low ω hE).trans (fail.trans (high ω hE k ne))))
    · exact .inl hE
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add_right
  refine (measureReal_iUnion_fintype_le bad).trans ((sum_le_sum fun k _ => tail k).trans ?_)
  simp

end PairedMetricRooting
