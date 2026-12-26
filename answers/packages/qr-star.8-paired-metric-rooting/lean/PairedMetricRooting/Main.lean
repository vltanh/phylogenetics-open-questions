module
public import PairedMetricRooting.Ballot
public import PairedMetricRooting.Product
public import PairedMetricRooting.Pool
public import PairedMetricRooting.Nearest
public import PairedMetricRooting.PairBound
public import PairedMetricRooting.Minimax
public import PairedMetricRooting.Ranking
public import PairedMetricRooting.Risk
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory

theorem vote_certificate {K N : ℕ} (ideal observed : Fin K → Fin N → Fin 3 → ℝ) (η : ℝ)
    (v : Fin K → Fin N → Fin 3)
    (err : ∀ k i j, |observed k i j - ideal k i j| ≤ 4*η)
    (nearest : ∀ k i, |observed k i (v k i)| ≤ |observed k i 0|)
    (lose : ∃ j, j ≠ 0 ∧ voteTotal v 0 ≤ voteTotal v j) :
    (K:ℝ) * N / 2 ≤ ∑ k, ∑ i, failureFlag (ideal k i 0) (ideal k i 1) (ideal k i 2) η := by
  obtain ⟨j,ne,loss⟩ := lose
  let X (k : Fin K) (i : Fin N) := failureFlag (ideal k i 0) (ideal k i 1) (ideal k i 2) η
  have good (k : Fin K) (i : Fin N)
      (ok : safe (ideal k i 0) (ideal k i 1) (ideal k i 2) η) : v k i = 0 := by
    obtain ⟨a,b⟩ := nearest_one _ _ _ _ _ _ _ ok.1 ok.2.1 ok.2.2
      (err k i 0) (err k i 1) (err k i 2)
    have better := nearest k i
    generalize h : v k i = w at *
    fin_cases w
    · rfl
    · exact (a.not_ge better).elim
    · exact (b.not_ge better).elim
  have hi : voteTotal v j ≤ ∑ k, ∑ i, X k i := by
    apply sum_le_sum
    intro k _
    apply sum_le_sum
    intro i _
    unfold X failureFlag
    split_ifs with e h
    · exact (ne (e.symm.trans (good k i h))).elim
    all_goals norm_num
  have lo : (K:ℝ)*N - ∑ k, ∑ i, X k i ≤ voteTotal v 0 := by
    have eq : (K:ℝ)*N = ∑ _k : Fin K, ∑ _i : Fin N, (1:ℝ) := by simp
    rw [eq,← sum_sub_distrib]
    apply sum_le_sum
    intro k _
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    by_cases h : safe (ideal k i 0) (ideal k i 1) (ideal k i 2) η
    · simp [X,failureFlag,h,good k i h]
    · simp [X,failureFlag,h]
      split <;> norm_num
  change (K:ℝ)*N/2 ≤ ∑ k, ∑ i, X k i
  linarith only [lo,hi,loss]

theorem pooled_risk {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hN : 0 < N) (hK : 0 < K)
    (ideal observed : Ω → Fin K → Fin N → Fin 3 → ℝ) (η : ℝ)
    (X : Fin K → Fin N → Ω → ℝ)
    (spec : ∀ k i ω, X k i ω =
      failureFlag (ideal ω k i 0) (ideal ω k i 1) (ideal ω k i 2) η)
    (hm : ∀ k i, Measurable (X k i)) (hi : ∀ k, iIndepFun (X k) μ)
    (p : ℝ) (hp : ∀ k i, ∫ ω, X k i ω ∂μ ≤ p) (h : p < 1/2)
    (E : Set Ω) (v : Ω → Fin K → Fin N → Fin 3)
    (err : ∀ ω ∈ E, ∀ k i j, |observed ω k i j - ideal ω k i j| ≤ 4*η)
    (nearest : ∀ ω k i, |observed ω k i (v ω k i)| ≤ |observed ω k i 0|) :
    μ.real {ω | ∃ j, j ≠ 0 ∧ voteTotal (v ω) 0 ≤ voteTotal (v ω) j} ≤
      μ.real Eᶜ + Real.exp (-2 * (N:ℝ) * (1/2-p)^2) := by
  have hb (k : Fin K) (i : Fin N) (ω : Ω) : X k i ω ∈ Set.Icc (0:ℝ) 1 := by
    rw [spec,failureFlag]
    split <;> simp
  have tail := matching_vote μ hN hK X hm hi hb p hp h
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl tail))
  intro ω bad
  by_cases hE : ω ∈ E
  · right
    change (K:ℝ)*N/2 ≤ ∑ k, ∑ i, X k i ω
    simp_rw [spec]
    exact vote_certificate _ _ _ _ (err ω hE) (nearest ω) bad
  · exact Or.inl hE

end PairedMetricRooting
