module

public import OrientedBlocks.Clocks
public import OrientedBlocks.FullInverse

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

/-- `lem:calibrator` A normalized centered eigenmode gives a scalar time calibration. -/
theorem eigen_calibration {σ : Type} [Fintype σ] (e : Emissions σ) (v : σ → ℝ)
    (γ T : ℝ) (hc : ∑ x, e.letter x * v x = 0)
    (hn : ∑ x, e.letter x * v x ^ 2 = 1)
    (hs : ∀ x, ∑ y, e.shared x y * v y = e.letter x * Real.exp (-γ*T) * v x) :
    calibrated e (covarianceTest v) γ T := by
  constructor
  · simp only [covarianceTest,independent,mul_assoc,←mul_sum,hc,mul_zero,sum_const_zero]
  · rw [covarianceTest]
    calc
      _ = ∑ x, (e.letter x * v x ^ 2)*Real.exp (-γ*T) := by
        refine sum_congr rfl fun x _ => ?_
        rw [hs]
        ring
      _ = _ := by rw [←sum_mul,hn,one_mul]

/-- `lem:calibrator` The equal-input channel supplies a valid explicit calibration. -/
theorem reset_calibration {σ : Type} [Fintype σ] (π : σ → ℝ) (hp : ∀ x, 0 < π x)
    (hs : ∑ x, π x = 1) (γ T : ℝ) (hg : 0 < γ) (ht : 0 < T) (x y : σ) (hn : x ≠ y) :
    validEmissions (resetChannel π (Real.exp (-γ*T))) ∧
    calibrated (resetChannel π (Real.exp (-γ*T))) (offDiagonal x y) γ T := by
  let r := Real.exp (-γ*T)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hg) ht)
  have h : 0 ≤ 1-r := (sub_pos.mpr hr).le
  have hd : π x * π y ≠ 0 := (mul_pos (hp x) (hp y)).ne'
  constructor
  · refine ⟨hp,hs,fun i j => ?_,fun i => ?_,fun j => ?_⟩
    · exact add_nonneg (mul_nonneg (mul_nonneg h (hp i).le) (hp j).le)
        (ite_nonneg (mul_pos (Real.exp_pos _) (hp i)).le le_rfl)
    · simp [resetChannel,sum_add_distrib,←mul_sum,hs]
      ring
    · simp [resetChannel,sum_add_distrib,←sum_mul,←mul_sum,hs]
      ring
  · constructor
    · simp [offDiagonal,independent,resetChannel,hd]
    · simp [offDiagonal,resetChannel,hn]
      field_simp [(hp x).ne',(hp y).ne']
      ring

theorem calibration_informs {σ : Type} {e : Emissions σ} {F : Emissions σ → ℝ}
    {γ T : ℝ} (h : calibrated e F γ T) : informative e := by
  by_contra hn
  have he : e = independent e := by
    have hu : e.shared = fun x y => e.letter x * e.letter y :=
      funext fun x => funext fun y => by
        by_contra hn'
        exact hn ⟨x,y,hn'⟩
    cases e
    simp_all [independent]
  have hh := h.1
  rw [←he,h.2] at hh
  exact (Real.exp_pos _).ne' hh

/-- `thm:calibration` A calibrated pair law determines times, rates, block laws and emissions. -/
theorem calibrated_identification {σ : Type} [Fintype σ] (count : Mass)
    (hc : probabilityMass count) (hcount : ∃ n > 0, 0 < count n)
    (b c : Parameters) (hb : valid b) (hc' : valid c) (e f : Emissions σ)
    (he : validEmissions e) (hf : validEmissions f)
    (F : Emissions σ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (t t' : Fin 2 → ℝ) (δ η δ' η' : ℝ)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i) (hδ : 0 < δ) (hη : 0 < η)
    (hδ' : 0 < δ') (hη' : 0 < η') (h : clocks b t δ η) (h' : clocks c t' δ' η')
    (hec : calibrated e F γ (totalTime t)) (hfc : calibrated f F γ (totalTime t'))
    (hobs : sameObservations count b c e f) :
    b = c ∧ e = f ∧ t = t' ∧ δ = δ' ∧ η = η' := by
  obtain ⟨rfl,rfl⟩ := full_identification count hc hcount b c hb hc' e f he hf
    (calibration_informs hec) hobs
  have ht₀ := Real.exp_injective (hec.2.symm.trans hfc.2)
  have ht₁ := mul_left_cancel₀ (neg_ne_zero.mpr hγ.ne') ht₀
  exact ⟨rfl,rfl,same_clocks ht ht' hδ hη hδ' hη' h h' ht₁⟩
end OrientedBlocks
