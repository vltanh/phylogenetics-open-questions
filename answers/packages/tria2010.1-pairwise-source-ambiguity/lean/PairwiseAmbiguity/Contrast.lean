module

public import PairwiseAmbiguity.Parity
public import PairwiseAmbiguity.Risk
public import PairwiseAmbiguity.Separation

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace PairwiseAmbiguity
open Finset
open scoped Classical

private theorem full_blend (w : ℝ) (hw : 0 < w ∧ w < 1)
    (p q : Pattern → ℝ) (hp : FullLaw p) (hq : FullLaw q) : FullLaw (blend w p q) := by
  refine ⟨fun x => add_pos (mul_pos (sub_pos.mpr hw.2) (hp.1 x)) (mul_pos hw.1 (hq.1 x)),?_⟩
  simp only [blend,sum_add_distrib,← mul_sum,hp.2,hq.2]
  ring

private theorem blend_expansion (w : ℝ) (r s : PairVector) (h g : ℝ) :
    blend w (expansion r h) (expansion s g) = expansion (mix w r s) ((1-w)*h + w*g) := by
  funext x
  unfold blend expansion mix
  ring

private theorem allPlus_mean (p : Pattern → ℝ) :
    featureMean allPlus p () = p (fun _ => true) := by
  simp [featureMean,allPlus,mul_ite,Pattern,Site]

/-- `thm:contrast` The same full-support quartet models resist Hamming tests but separate by one pattern count. -/
theorem binary_contrast (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∃ A B c d, Positive A c ∧ Positive B d ∧
      (let p := cfn .ab_cd a b
       let q := blend w (cfn .ab_cd A c) (cfn .ac_bd B d)
       FullLaw p ∧ FullLaw q ∧
       (∀ t k, omits t k → ∑ x, t x * p x = ∑ x, t x * q x) ∧
       (∑ x, parity x * p x) * (1+w/2) < ∑ x, parity x * q x ∧
       (∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∀ test : (Fin 4 → Fin 4 → ℕ) → ℝ,
         (∀ z, 0 ≤ test z ∧ test z ≤ 1) → η ≤ testingError (m := m) p q test) ∧
       ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m : ℕ, ∃ t : (Unit → ℕ) → ℝ,
         (∀ z, t z = 0 ∨ t z = 1) ∧ risk allPlus p q m t ≤ 2 * ρ^m) := by
  obtain ⟨A,B,c,d,hA,hB,eq,gap⟩ := quantitative_match a b w ha hw hbound
  let p := cfn .ab_cd a b
  let q := blend w (cfn .ab_cd A c) (cfn .ac_bd B d)
  have hp : FullLaw p := cfn_law _ _ _ ha
  have hq : FullLaw q := full_blend w ⟨hw,(small_weight _ _ _ ha hbound).2⟩ _ _
    (cfn_law _ _ _ hA) (cfn_law _ _ _ hB)
  let r := fidelity .ab_cd a b
  let g := (1-w)*fourth A + w*fourth B
  have ep : p = expansion r (fourth a) := binary_formula _ _ _
  have eq' : q = expansion r g := by
    unfold q
    rw [binary_formula,binary_formula,blend_expansion,eq]
  have hm (i j : Fin 4) : means p i j = means q i j := by
    rw [ep,eq']
    exact pair_means _ _ _ _ _
  have hi : featureMean allPlus p () < featureMean allPlus q () := by
    rw [allPlus_mean,allPlus_mean,ep,eq']
    have h0 : 0 < fourth a := prod_pos fun i _ => (ha.1 i).1
    have h : fourth a < g := lt_trans (lt_mul_of_one_lt_right h0 (by linarith)) gap
    unfold expansion
    simp only [parity,signOf,↓reduceIte,prod_const_one]
    linarith
  refine ⟨A,B,c,d,hA,hB,hp,hq,?_,?_,aggregate_lower (by decide) p q hp hq hm,
    unequal_mean_test allPlus p q hp hq () hi⟩
  · change ∀ t k, omits t k → ∑ x, t x * p x = ∑ x, t x * q x
    rw [ep,eq']
    exact fun t k ht => lower_marginals _ _ _ t k ht
  · change (∑ x, parity x * p x) * (1+w/2) < ∑ x, parity x * q x
    rw [ep,eq',parity_mean,parity_mean]
    exact gap

end PairwiseAmbiguity
