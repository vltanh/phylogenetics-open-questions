module

public import CycleSpectral.Sample
public import CycleSpectral.TrialAngles
public import CycleSpectral.Trial19
public import CycleSpectral.Trial20

open scoped Classical Topology

@[expose] public noncomputable section

namespace CycleSpectral

open Finset Filter Matrix

open Audit Phylogenetics

theorem distinct_twenty : ¬ SameCyclicOrder movedTwenty (Equiv.refl _) := by
  unfold SameCyclicOrder
  decide +kernel

theorem nineteen_margin :
    ∃ plane : TwoPlane (populationF (boundaryPattern 19)),
      Separated plane 3 ∧ HasMargin (points plane) (Equiv.refl _) (1/100000000) ∧
      180/1000000000 < wedge (points plane 17) (points plane 18) ∧
      wedge (points plane 17) (points plane 18) < 181/1000000000 := by
  have h :=
    certified (by decide) (Equiv.refl _) 15 17 18 (by decide +kernel) rfl rfl
      (by norm_num [Lower.eigen₁,M]) (by norm_num [Lower.eigen₂,M])
      (by norm_num) Lower.checked
  norm_num [Z.val] at h ⊢
  exact h

theorem twenty_margin :
    ∃ plane : TwoPlane (populationF (boundaryPattern 20)),
      Separated plane 3 ∧ HasMargin (points plane) movedTwenty (1/100000000) ∧
      -540/10000000000 < wedge (points plane 18) (points plane 19) ∧
      wedge (points plane 18) (points plane 19) < -539/10000000000 := by
  have h :=
    certified (by decide) movedTwenty 16 18 19 (by decide +kernel) rfl rfl
      (by norm_num [Upper.eigen₁,M]) (by norm_num [Upper.eigen₂,M])
      (by norm_num) Upper.checked
  norm_num [Z.val] at h ⊢
  exact h

theorem boundary_nineteen :
    ∃ (plane : TwoPlane (populationF (boundaryPattern 19))) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) (Equiv.refl _) ∧
      180/1000000000 < wedge (points plane 17) (points plane 18) ∧
      wedge (points plane 17) (points plane 18) < 181/1000000000 := by
  obtain ⟨p,h,hm,hw⟩ := nineteen_margin
  exact ⟨p,3,by norm_num,h,hm.1,hw⟩

theorem boundary_twenty :
    ∃ (plane : TwoPlane (populationF (boundaryPattern 20))) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) movedTwenty ∧
      ¬ AngularOrder (points plane) (Equiv.refl _) ∧
      -540/10000000000 < wedge (points plane 18) (points plane 19) ∧
      wedge (points plane 18) (points plane 19) < -539/10000000000 := by
  obtain ⟨p,h,hm,hw⟩ := twenty_margin
  exact ⟨p,3,by norm_num,h,hm.1,fun ho => distinct_twenty (angular_unique hm.1 ho),hw⟩

theorem failure_neighborhood (G : Matrix (Fin 20) (Fin 20) ℝ)
    (hG : SymmetricConstant G)
    (herr : CenteredError (populationF (boundaryPattern 20)) G (1/200000000)) :
    Recovers G movedTwenty ∧ ¬Recovers G (Equiv.refl _) := by
  obtain ⟨p,h,hm,_⟩ := twenty_margin
  have hr := stable_centered (by decide) _ G hG p movedTwenty 3 (1/100000000)
    (1/200000000) (by norm_num) (by norm_num) (by norm_num) h hm herr (by norm_num)
  exact ⟨hr,fun he => distinct_twenty (unique_order (by decide) G _ _ hr he)⟩

open MeasureTheory ProbabilityTheory

theorem twenty_success_bound {m : ℕ} (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Ω → Matrix (Fin 20) (Fin 20) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = populationF (boundaryPattern 20) i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ 153)
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω)) :
    (μ {ω | Recovers (fun i j => (∑ k, X k ω i j) / (m : ℝ)) (Equiv.refl _)}).toReal ≤
      HoeffdingBound 20 m 3 (1/100000000) := by
  obtain ⟨p,h,hm',_⟩ := twenty_margin
  have hs : SymmetricConstant (populationF (boundaryPattern 20)) :=
    ⟨fun i j => (symmetric _).apply j i,_,constant_rows _⟩
  have hg := sample_order_bound (by decide) hm μ X hX hi _ hs hmeans
    (by simpa only [show (20-2).choose 2 = 153 by decide,Nat.cast_ofNat] using hrange)
    hdiag hmat p movedTwenty _ _ (by norm_num) (by norm_num) h hm'
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)) hg
  intro ω ht hσ
  exact distinct_twenty (unique_order (by decide) _ _ _ hσ ht)

end CycleSpectral
