module

public import TwoCycleChains.Rank

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

open scoped Topology ContDiff
open Filter

private lemma analytic_entry (i j : Fin 4) :
    ContDiff ℝ ⊤ (fun p => jacobian p i j) := by
  have h : ContDiff ℝ ⊤ (fderiv ℝ blockMap) := block_analytic.fderiv_right le_top
  simp only [jacobian,LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe]
  exact contDiff_pi.mp (h.clm_apply contDiff_const) i

lemma analytic_det : ContDiff ℝ ⊤ (fun p => (jacobian p).det) := by
  have he := analytic_entry
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    Matrix.det_fin_three,Matrix.submatrix_apply]
  fun_prop

theorem regular_open : IsOpen regularSet := by
  exact isOpen_ne_fun analytic_det.continuous continuous_const

theorem regular_dense : Dense regularSet := by
  rw [dense_iff_inter_open]
  intro U hU hU'
  obtain ⟨p,hp⟩ := hU'
  by_contra h
  have heq : (fun q => (jacobian q).det) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact by_contra fun hq' => h ⟨q,hq,hq'⟩
  have hh := analytic_det.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (Set.mem_univ p) heq (Set.mem_univ referencePoint)
  simp only [reference_det] at hh
  norm_num at hh

theorem regular_image (p : Fin 4 → ℝ) (hp : p ∈ regularSet)
    (U : Set (Fin 4 → ℝ)) (hu : U ∈ 𝓝 p) : blockMap '' U ∈ 𝓝 (blockMap p) := by
  have hm : IsUnit (jacobian p) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp)
  have hi : Function.Injective (fderiv ℝ blockMap p).toLinearMap := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_isUnit hm
    simpa only [jacobian,LinearMap.toMatrix'_mulVec] using hxy
  have hs := LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi)
  rw [← (block_analytic.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hs]
  exact image_mem_map hu

end TwoCycleChains
