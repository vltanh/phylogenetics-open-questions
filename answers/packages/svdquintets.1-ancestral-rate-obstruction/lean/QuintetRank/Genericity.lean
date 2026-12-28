import QuintetRank.Structure
import Mathlib.Analysis.Analytic.Uniqueness

set_option autoImplicit false

namespace QuintetRank

open Set Filter
open scoped Topology

/-- The analytic identity principle turns a single nonzero witness into density
of nonzero values throughout an open connected parameter domain. -/
theorem analytic_nonzero_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (U : Set E) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (w : E) (hw : w ∈ U) (hfw : f w ≠ 0) :
    U ⊆ closure {x | x ∈ U ∧ f x ≠ 0} := by
  intro x hx
  rw [mem_closure_iff_frequently]
  by_contra hn
  have hev : ∀ᶠ y in 𝓝 x, y ∉ {z | z ∈ U ∧ f z ≠ 0} := by
    simpa only [not_frequently] using hn
  have hz : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev, hU.mem_nhds hx] with y hny hy
    change f y = 0
    by_contra hne
    exact hny ⟨hy, hne⟩
  have hall := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx hz
  exact hfw (hall hw)

/-- Generic rank sixteen for any analytic parameterization containing the
explicit witness. The model's analyticity and its embedding remain explicit
hypotheses; no stochastic-model identification is hidden in this theorem. -/
theorem analytic_full_rank_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix Pair Triple ℝ) (U : Set E) (hU : IsOpen U)
    (hconn : IsPreconnected U)
    (hminor : AnalyticOnNhd ℝ
      (fun x => ((A x).submatrix selectedRow selectedCol).det) U)
    (w : E) (hw : w ∈ U) (hAw : A w = reducedFlat) :
    U ⊆ closure {x | x ∈ U ∧ (A x).rank = 16} := by
  have hwitness : ((A w).submatrix selectedRow selectedCol).det ≠ 0 := by
    rw [hAw]
    exact real_model_minor_det_ne_zero
  have hdense := analytic_nonzero_dense
    (fun x => ((A x).submatrix selectedRow selectedCol).det)
    U hU hconn hminor w hw hwitness
  have hsub : {x | x ∈ U ∧ ((A x).submatrix selectedRow selectedCol).det ≠ 0} ⊆
      {x | x ∈ U ∧ (A x).rank = 16} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hfull := Matrix.rank_of_det_ne_zero hx.2
    have hle := Matrix.rank_submatrix_le (A x) selectedRow selectedCol
    have hupper := Matrix.rank_le_card_height (A x)
    norm_num [BlockIndex, Pair, Charge] at hfull hupper
    omega
  exact hdense.trans (closure_mono hsub)

end QuintetRank
