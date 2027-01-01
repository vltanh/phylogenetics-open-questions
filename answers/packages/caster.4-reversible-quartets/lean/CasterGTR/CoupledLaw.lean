module

public import CasterGTR.RootedPaths
import Wastral.Length.Sources

/-! # Equality of quartet laws under the clock coupling

Only the root row of the final source arrays enters the compact sampler.
The other entries in the coupling need not be independent. -/

@[expose] public noncomputable section

open Wastral MeasureTheory ProbabilityTheory Finset
namespace CasterGTR.History.Coupling

private theorem iterated {F : Trial → ℝ} (hm : Measurable F) {C : ℝ} (h : ∀ p, |F p| ≤ C) :
    (∫ p, F p ∂trial) =
      ∫ w, ∫ u, ∫ ω, ∫ q : Fin 3, F (u,w,q,ω) ∂uniformOn Set.univ
        ∂sourcesLaw ∂expMeasure 3 ∂expMeasure 1 := by
  let e : (ℝ × ℝ) × Late ≃ᵐ Trial := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (((expMeasure 3).prod (expMeasure 1)).prod late) trial :=
    measurePreserving_prodAssoc _ _ _
  have hf : Integrable F trial :=
    Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun a => by
      simpa using h a)
  have hi : Integrable (fun x => F (e x)) (((expMeasure 3).prod (expMeasure 1)).prod late) :=
    (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← he.integral_comp' F, integral_prod _ hi, integral_prod_symm _ hi.integral_prod_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hu : Integrable (fun t : Late => F (u,w,t)) late :=
    Integrable.of_bound ((hm.comp measurable_prodMk_left).comp
      measurable_prodMk_left).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun t => by simpa using h (u,w,t))
  exact integral_prod_symm _ hu

private def collect (F : Draw → ℝ) (a w u d e g : ℝ) (i j : Fin 3) (k : Fin 6) :=
  F (payload a u w d e g i j k)

private theorem pack_m (a u w : ℝ) (i : Fin 3) (ω : Sources) :
    payload a u w (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2) i (ω.pick3 2) (ω.pick4 2) =
      (a,u,w,i,fun _ => ω.1 2,fun _ => ω.pick3 2,fun _ => ω.pick4 2) := by
  have h : ![ω.clock 2 0,ω.clock 2 1,ω.clock 2 2] = ω.1 2 := by
    funext n; fin_cases n <;> rfl
  simp only [payload,h]

private theorem read_row (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T h a u w : ℝ)
    (i : Fin 3) (ω : Sources) :
    draw b o v r τ T h (payload a u w (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
      i (ω.pick3 2) (ω.pick4 2)) = draw b o v r τ T h (a,u,w,i,ω) := by
  rw [pack_m]
  rfl

private theorem tail_avg (f : Fin 3 → Fin 3 → Fin 6 → ℝ) :
    pickAvg (fun _ j k => (3:ℝ)⁻¹ * ∑ i, f i j k) = pickAvg f := by
  unfold pickAvg
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat, ← mul_sum]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset (Fin 3))) (t := (univ : Finset (Fin 3)))]
  ring

private theorem root_integral {F : Draw → ℝ} (hm : Measurable F)
    {C : ℝ} (h : ∀ p, |F p| ≤ C)
    (hs : ∀ a u w i (ω : Sources), collect F a w u (ω.clock 2 0) (ω.clock 2 1)
      (ω.clock 2 2) i (ω.pick3 2) (ω.pick4 2) = F (a,u,w,i,ω))
    (a w u : ℝ) :
    (∫ ω, ∫ q : Fin 3, F (a,u,w,q,ω) ∂uniformOn Set.univ ∂sourcesLaw) =
      ∫ d, ∫ e, ∫ g, pickAvg (collect F a w u d e g)
        ∂expMeasure 6 ∂expMeasure 3 ∂expMeasure 1 := by
  let G := fun (_ _ _ d e g : ℝ) (_ j : Fin 3) (k : Fin 6) =>
    (3:ℝ)⁻¹ * ∑ i, collect F a w u d e g i j k
  have hm' (i j k) : Measurable fun v : Fin 6 → ℝ =>
      G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k := by
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun t _ => ?_)
    refine hm.comp ?_
    unfold payload
    refine Measurable.prodMk measurable_const (Measurable.prodMk measurable_const
      (Measurable.prodMk measurable_const (Measurable.prodMk measurable_const
      (Measurable.prodMk ?_ measurable_const))))
    apply Measurable.of_eval
    intro _
    apply Measurable.of_eval
    intro n
    fin_cases n
    · exact measurable_pi_apply 3
    · exact measurable_pi_apply 4
    · exact measurable_pi_apply 5
  have h' : ∀ a b c d e g i j k, |G a b c d e g i j k| ≤ C := by
    intro _ _ _ d e g _ j k
    unfold G
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹)]
    apply le_trans (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun i _ => h (payload a u w d e g i j k)))) (by norm_num : 0 ≤ (3:ℝ)⁻¹))
    simp
  have H := integral_sourcesLaw_coords G hm' h'
  simp only [G,hs,tail_avg,integral_const,probReal_univ,one_smul] at H
  simpa only [integral_uniformOn_univ, Fintype.card_fin, Nat.cast_ofNat] using H

private theorem reindex_avg (b early middle : Bool) (F : Picks → ℝ) :
    pickAvg (fun i j k => F (index b early middle (i,j,k))) =
      pickAvg (fun i j k => F (i,j,k)) := by
  have h := Equiv.sum_comp (Equiv.ofBijective _ (index_bijective b early middle)) F
  simp only [Fintype.sum_prod_type,Equiv.ofBijective_apply] at h
  exact congrArg (· / 54) h

private theorem measurable_pick (b : Bool) (h T : ℝ) (p : Picks) :
    Measurable fun v : Fin 6 → ℝ => index b (decide (v 0 < h)) (decide (v 2 < T)) p := by
  have hm (x : ℝ) (i : Fin 6) :
      Measurable fun v : Fin 6 → ℝ => decide (v i < x) := by
    rw [show (fun v : Fin 6 → ℝ => decide (v i < x)) = fun v =>
      if v i < x then true else false from by funext v; split <;> simp_all]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const
  exact (measurable_of_finite (fun q : Bool × Bool => index b q.1 q.2 p)).comp
    ((hm h 0).prodMk (hm T 2))

private def input (b : Bool) (h T : ℝ) (a w u d e g : ℝ) (i j : Fin 3) (k : Fin 6) : Draw :=
  let p := index b (decide (a < h)) (decide (u < T)) (i,j,k)
  payload a u w d e g p.1 p.2.1 p.2.2

private theorem input_measurable (b : Bool) (h T : ℝ) (i j : Fin 3) (k : Fin 6) :
    Measurable fun v : Fin 6 → ℝ => input b h T (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k := by
  have hm := measurable_pick b h T (i,j,k)
  refine Measurable.prodMk (measurable_pi_apply 0) (Measurable.prodMk (measurable_pi_apply 2)
    (Measurable.prodMk (measurable_pi_apply 1) (Measurable.prodMk hm.fst
    (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)))))
  · apply Measurable.of_eval
    intro _
    apply Measurable.of_eval
    intro n
    fin_cases n
    · exact measurable_pi_apply 3
    · exact measurable_pi_apply 4
    · exact measurable_pi_apply 5
  · exact Measurable.of_eval fun _ => hm.snd.fst
  · exact Measurable.of_eval fun _ => hm.snd.snd

/-- The compact unrooted quartet and the coupled rooted recursion give
the same expectation for every bounded measurable test of the raw quartet. Paper `lem:clocks`. -/
theorem coupled_expectation (b : Bool) (o : Leaves) (v : Leaves → ℝ) (r τ T h : ℝ)
    {F : Raw → ℝ} (hm : Measurable F) {C : ℝ} (hC : ∀ p, |F p| ≤ C) :
    ∫ ω, F (draw b o v r τ T h (coupled b h T ω)) ∂sourcesLaw =
      ∫ p, F (draw b o v r τ T h p) ∂law := by
  let D := fun p => F (draw b o v r τ T h p)
  have hd : Measurable D := hm.comp (measurable_draw _ _ _ _ _ _ _)
  have hc (p) : |D p| ≤ C := hC _
  have hs a u w i (ω : Sources) : collect D a w u (ω.clock 2 0) (ω.clock 2 1)
      (ω.clock 2 2) i (ω.pick3 2) (ω.pick4 2) = D (a,u,w,i,ω) := by
    unfold collect D
    rw [read_row]
  let G := fun a w u d e g i j k => D (input b h T a w u d e g i j k)
  have H := integral_sourcesLaw_coords G (fun i j k =>
    hd.comp (input_measurable b h T i j k)) (C := C) (fun _ _ _ _ _ _ _ _ _ => hc _)
  have he a w u d e g : pickAvg (G a w u d e g) = pickAvg (collect D a w u d e g) :=
    reindex_avg b (decide (a < h)) (decide (u < T))
      (fun p => collect D a w u d e g p.1 p.2.1 p.2.2)
  simp only [he,← root_integral hd hc hs] at H
  refine H.trans ?_
  rw [law,integral_prod_of_abs_le hd hc]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
    (iterated (F := fun t => D (a,t)) (hd.comp measurable_prodMk_left) (fun t => hc _)).symm)

end CasterGTR.History.Coupling
