module

public import CycleSpectral.Boundary
public import CycleSpectral.Four
public import CycleSpectral.Five

@[expose] public noncomputable section

namespace CycleSpectral
open MeasureTheory ProbabilityTheory Filter

private lemma finite_tail {d : ℕ} (hd : 4 ≤ d) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Summable fun n : ℕ => HoeffdingBound d (n+1) δ η := by
  let q := δ * η / (((d-1 : ℕ) : ℝ) * (8+2*η) * ((d-2).choose 2 : ℝ))
  have h₁ : 0 < d-1 := by omega
  have h₂ : 0 < (d-2).choose 2 := Nat.choose_pos (by omega)
  have hq : 0 < q := by unfold q; positivity
  have hneg : -2 * q^2 < 0 := mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have h := Real.summable_exp_nat_mul_of_ge hneg (f := fun n => ((n+1 : ℕ) : ℝ))
    (fun n => by norm_cast; omega)
  refine (h.mul_left (2 * (d.choose 2 : ℝ))).congr ?_
  intro n
  unfold HoeffdingBound
  dsimp [q]
  ring_nf

/-- Along nested samples the separated order stabilizes almost surely. -/
theorem eventual_order {d : ℕ} (hd : 4 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : SymmetricConstant F)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d)) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsep : Separated plane δ)
    (hgap : HasMargin (points plane) order η) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) order := by
  let bad := fun n : ℕ => {ω | ¬Recovers
    (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) order}
  have hb (n : ℕ) : (μ (bad n)).toReal ≤ HoeffdingBound d (n+1) δ η :=
    sample_order_bound hd (Nat.succ_pos n) μ (fun k : Fin (n+1) => X k.val)
      (fun k => hX k.val) (hi.precomp Fin.val_injective) F hF (fun k => hmeans k.val)
      (fun k => hrange k.val) (fun k => hdiag k.val) (fun k => hmat k.val)
      plane order δ η hδ hη hsep hgap
  have hs := (finite_tail hd hδ hη).of_nonneg_of_le (fun n => ENNReal.toReal_nonneg) hb
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hs
  simp only [ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
  have ht : ∑' n, μ (bad n) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
  simpa only [bad, Set.mem_ofPred_eq, not_not] using (ae_eventually_notMem ht)

theorem small_consistency {d : ℕ} (hd : 4 ≤ d) (hle : d ≤ 5)
    (p : Parameters d) (hp : Positive p)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = populationF p i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) (Equiv.refl _) := by
  have hm : ∃ (plane : TwoPlane (populationF p)) (δ η : ℝ),
      0 < δ ∧ 0 < η ∧ Separated plane δ ∧ HasMargin (points plane) (Equiv.refl _) η := by
    rcases (show d = 4 ∨ d = 5 by omega) with rfl | rfl
    · obtain ⟨P,δ,hδ,hs,hg,_⟩ := four_margin p hp
      exact ⟨P,δ,1/2,hδ,by norm_num,hs,hg⟩
    exact five_margin p hp
  obtain ⟨P,δ,η,hδ,hη,hs,hg⟩ := hm
  exact eventual_order hd μ X hX hi (populationF p)
    ⟨fun i j => (symmetric p).apply j i, _, constant_rows p⟩ hmeans hrange hdiag hmat
    P _ δ η hδ hη hs hg

theorem twenty_persistent_failure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Matrix (Fin 20) (Fin 20) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = populationF (boundaryPattern 20) i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ 153)
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) movedTwenty ∧
      ¬Recovers (fun i j => (∑ k : Fin (n+1), X k.val ω i j) / ((n+1 : ℕ) : ℝ)) (Equiv.refl _) := by
  obtain ⟨P,hs,hg,_⟩ := twenty_margin
  have he := eventual_order (by decide : 4 ≤ 20) μ X hX hi (populationF (boundaryPattern 20))
    ⟨fun i j => (symmetric _).apply j i, _, constant_rows _⟩ hmeans
    (by simpa only [show (20-2).choose 2 = 153 by decide, Nat.cast_ofNat] using hrange)
    hdiag hmat P movedTwenty _ _ (by norm_num) (by norm_num) hs hg
  filter_upwards [he] with ω hω
  filter_upwards [hω] with n hn
  exact ⟨hn,fun h => distinct_twenty (unique_order (by decide) _ _ _ hn h)⟩

end CycleSpectral
