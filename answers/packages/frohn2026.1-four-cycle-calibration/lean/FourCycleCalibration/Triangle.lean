module

public import FourCycleCalibration.TriangleDefs
public import FourCycleCalibration.Model
public import FourCycleCalibration.DNA
public import FourCycleCalibration.Parity

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option Elab.async false

namespace FourCycleCalibration

theorem observe_triangle (r s t v : Bool) (a b c e g : ℝ) (p : Leaf → ℝ) :
    observe r s t v (triangleLaw a b c e g p) =
      ∑ x, ∑ y, ∑ z, ∑ w, (1/2 : ℝ)*cfnKernel a x y*
        (g*cfnKernel b y z+(1-g)*cfnKernel c x z)*cfnKernel e z w *
          response r (p 0) x * response s (p 1) y * response t (p 2) w * response v (p 3) w := by
  have he : triangleLaw a b c e g p =
      ∑ x, ∑ y, ∑ z, ∑ w, emit p x y w w ((1/2 : ℝ)*cfnKernel a x y*
        (g*cfnKernel b y z+(1-g)*cfnKernel c x z)*cfnKernel e z w) := by
    funext i j k l
    simp only [triangleLaw, Finset.sum_apply, emit]
  rw [he]
  simp only [map_sum, observe_emit]

/-- `thm:collision` -/
theorem triangle_literal_normalization (a b c e g : ℝ) (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      triangleLaw a b c e g p s₀ s₁ s₂ s₃) = 1 := by
  rw [observe_total_eq (triangleLaw a b c e g p), observe_triangle]
  norm_num [response, cfnKernel, Fin.sum_univ_two]; ring

/-- `thm:collision` -/
theorem triangle_law_nonnegative {a b c e g : ℝ} (p : Leaf → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s₀ s₁ s₂ s₃ : Bit) : 0 ≤ triangleLaw a b c e g p s₀ s₁ s₂ s₃ := by
  have hg1 : 0 ≤ 1-g := sub_nonneg.mpr hg'
  unfold triangleLaw
  apply Finset.sum_nonneg
  intro u₀ _
  apply Finset.sum_nonneg
  intro u₁ _
  apply Finset.sum_nonneg
  intro u₂ _
  apply Finset.sum_nonneg
  intro h _
  have hkA := kernel_nonnegative ha ha' u₀ u₁
  have hkB := kernel_nonnegative hb hb' u₁ u₂
  have hkC := kernel_nonnegative hc hc' u₀ u₂
  have hkE := kernel_nonnegative he he' u₂ h
  have hkP0 := kernel_nonnegative (hp 0).1 (hp 0).2 u₀ s₀
  have hkP1 := kernel_nonnegative (hp 1).1 (hp 1).2 u₁ s₁
  have hkP2 := kernel_nonnegative (hp 2).1 (hp 2).2 h s₂
  have hkP3 := kernel_nonnegative (hp 3).1 (hp 3).2 h s₃
  positivity

/-- `thm:collision` -/
theorem triangle_literal_correlations (a b c e g : ℝ) (p : Leaf → ℝ) (i : Pair) :
    lawCorrelation (triangleLaw a b c e g p) i = triangleCorrelations a b c e g p i := by
  unfold lawCorrelation
  rw [observe_pair_eq i (triangleLaw a b c e g p)]
  fin_cases i <;> norm_num [observePair, triangleCorrelations, triangleU, triangleV,
    observe_triangle, response, bitSign, cfnKernel, Fin.sum_univ_two] <;> ring

/-- `thm:collision` -/
theorem triangle_product_formulas (a b c e g : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (lawCorrelation (triangleLaw a b c e g p)) i =
      pendantFactor p * ![a,e^2*triangleU a b c g*triangleV a b c g,
        e^2*triangleU a b c g*triangleV a b c g] i := by
  unfold pairProducts
  simp_rw [triangle_literal_correlations]
  fin_cases i <;> norm_num [triangleCorrelations, pendantFactor] <;> ring

/-- `thm:collision` -/
theorem correlation_swap_middle (L : Bit → Bit → Bit → Bit → ℝ) (i : Pair) :
    lawCorrelation (swapMiddleLaw L) i = lawCorrelation L (swapMiddlePair i) := by
  fin_cases i <;>
    norm_num [lawCorrelation, swapMiddleLaw, swapMiddlePair, pairs, Fin.sum_univ_succ] <;>
    ring

/-- `thm:collision` -/
theorem triangle_witness_correlations (i : Pair) :
    triangleWitnessCorrelations i = collisionCorrelations i := by
  unfold triangleWitnessCorrelations triangleWitnessLaw
  rw [triangle_literal_correlations]
  fin_cases i <;>
    norm_num [triangleCorrelations, triangleU, triangleV,
      triangleWitnessPendants, collisionCorrelations]

/-- `thm:collision` -/
theorem sunlet_witness_correlations (i : Pair) :
    sunletWitnessCorrelations i = collisionCorrelations i := by
  unfold sunletWitnessCorrelations sunletWitnessLaw
  rw [correlation_swap_middle]
  change literalCorrelation (1/7) (1/7) (7/25) (7/25) (1/2)
      (fun _ => 1/2) (swapMiddlePair i) = collisionCorrelations i
  rw [literal_correlation_formulas]
  fin_cases i <;> norm_num [correlations, swapMiddlePair, collisionCorrelations]

/-- `thm:collision` -/
theorem pair_summary_collision : triangleWitnessCorrelations = sunletWitnessCorrelations := by
  funext i
  rw [triangle_witness_correlations, sunlet_witness_correlations]

/-- `thm:collision` -/
theorem collision_products (i : Fin 3) :
    pairProducts triangleWitnessCorrelations i = ![(1/19600 : ℝ),1/784,1/784] i := by
  unfold pairProducts
  simp_rw [triangle_witness_correlations]
  fin_cases i <;> norm_num [collisionCorrelations]

/-- `thm:collision` -/
theorem collision_parameters_positive (i : Fin 10) :
    0 < collisionParameters i ∧ collisionParameters i < 1 := by
  fin_cases i <;> norm_num [collisionParameters]

theorem cfnKernel_pos {t : ℝ} (x y : Bit) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < cfnKernel t x y := by
  unfold cfnKernel
  split <;> linarith

/-- `thm:collision` -/
theorem triangle_witness_law_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < triangleWitnessLaw s₀ s₁ s₂ s₃ := by
  unfold triangleWitnessLaw triangleLaw
  apply Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  apply Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  apply Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
  apply Finset.sum_pos (fun l _ => ?_) Finset.univ_nonempty
  have h1 := cfnKernel_pos (t := 1/144) i j (by norm_num) (by norm_num)
  have h2 := cfnKernel_pos (t := 28/29) j k (by norm_num) (by norm_num)
  have h3 := cfnKernel_pos (t := 28/29) i k (by norm_num) (by norm_num)
  have h4 := cfnKernel_pos (t := 6/7) k l (by norm_num) (by norm_num)
  have h5 := cfnKernel_pos (t := triangleWitnessPendants 0) i s₀
    (by norm_num [triangleWitnessPendants]) (by norm_num [triangleWitnessPendants])
  have h6 := cfnKernel_pos (t := triangleWitnessPendants 1) j s₁
    (by norm_num [triangleWitnessPendants]) (by norm_num [triangleWitnessPendants])
  have h7 := cfnKernel_pos (t := triangleWitnessPendants 2) l s₂
    (by norm_num [triangleWitnessPendants]) (by norm_num [triangleWitnessPendants])
  have h8 := cfnKernel_pos (t := triangleWitnessPendants 3) l s₃
    (by norm_num [triangleWitnessPendants]) (by norm_num [triangleWitnessPendants])
  have hg : (0:ℝ) < 1 - 1/2 := by norm_num
  positivity

/-- `thm:collision` -/
theorem sunlet_witness_law_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < sunletWitnessLaw s₀ s₁ s₂ s₃ := by
  unfold sunletWitnessLaw swapMiddleLaw mixtureLaw tree1Law tree2Law
  apply add_pos <;> apply mul_pos (by norm_num)
  all_goals
    apply Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    apply Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
    apply Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    apply Finset.sum_pos (fun l _ => ?_) Finset.univ_nonempty
    have h1 := cfnKernel_pos (t := 1/7) j i (by norm_num) (by norm_num)
    have h2 := cfnKernel_pos (t := 1/7) j k (by norm_num) (by norm_num)
    have h3 := cfnKernel_pos (t := 7/25) k l (by norm_num) (by norm_num)
    have h4 := cfnKernel_pos (t := 7/25) i l (by norm_num) (by norm_num)
    have h5 := cfnKernel_pos (t := 1/2) i s₀ (by norm_num) (by norm_num)
    have h6 := cfnKernel_pos (t := 1/2) j s₂ (by norm_num) (by norm_num)
    have h7 := cfnKernel_pos (t := 1/2) k s₁ (by norm_num) (by norm_num)
    have h8 := cfnKernel_pos (t := 1/2) l s₃ (by norm_num) (by norm_num)
    positivity

noncomputable def firstMoment (L : JointLaw) (r : Leaf) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, bitSign (![i,j,k,l] r) * L i j k l

theorem observe_first_eq (L : JointLaw) (r : Leaf) :
    firstMoment L r = ![observe true false false false, observe false true false false,
      observe false false true false, observe false false false true] r L := by
  fin_cases r <;> simp [firstMoment, observe, character]

theorem first_swap_middle (L : JointLaw) (r : Leaf) :
    firstMoment (swapMiddleLaw L) r = firstMoment L (![0,2,1,3] r) := by
  fin_cases r <;>
    norm_num [firstMoment, swapMiddleLaw, bitSign, Fin.sum_univ_two] <;> ring

theorem marginal_expansion (L : JointLaw) (r : Pair) (x y : Bit) :
    4 * lawPairMarginal L r x y =
      (∑ i, ∑ j, ∑ k, ∑ l, L i j k l) +
      bitSign x * firstMoment L (pairs r).1 + bitSign y * firstMoment L (pairs r).2 +
      bitSign x * bitSign y * lawCorrelation L r := by
  simp only [lawPairMarginal, firstMoment, lawCorrelation, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  generalize ![i,j,k,l] (pairs r).1 = a
  generalize ![i,j,k,l] (pairs r).2 = b
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num [bitSign] <;> ring

theorem marginal_of_moments (L : JointLaw) (r : Pair) (x y : Bit)
    (ht : (∑ i, ∑ j, ∑ k, ∑ l, L i j k l) = 1) (hf : ∀ j, firstMoment L j = 0) :
    lawPairMarginal L r x y = (1/2 : ℝ) * cfnKernel (lawCorrelation L r) x y := by
  have he := marginal_expansion L r x y
  rw [ht, hf, hf] at he
  fin_cases x <;> fin_cases y <;> norm_num [cfnKernel, bitSign] at * <;> linarith

/-- `thm:collision` The literal pair marginals agree at the collision. -/
theorem collision_pair_marginals (i : Pair) (x y : Bit) :
    lawPairMarginal triangleWitnessLaw i x y =
      (1/2 : ℝ)*cfnKernel (collisionCorrelations i) x y ∧
    lawPairMarginal sunletWitnessLaw i x y =
      (1/2 : ℝ)*cfnKernel (collisionCorrelations i) x y := by
  constructor
  · rw [← triangle_witness_correlations i]
    apply marginal_of_moments
    · exact triangle_literal_normalization _ _ _ _ _ _
    · intro j
      rw [observe_first_eq]
      fin_cases j <;> norm_num [triangleWitnessLaw, observe_triangle, response,
        bitSign, cfnKernel, Fin.sum_univ_two] <;> ring
  · rw [← sunlet_witness_correlations i]
    apply marginal_of_moments
    · unfold sunletWitnessLaw swapMiddleLaw
      apply Eq.trans _ (literal_normalization (1/7) (1/7) (7/25) (7/25) (1/2) (fun _ => 1/2))
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
    · intro j
      unfold sunletWitnessLaw
      rw [first_swap_middle, observe_first_eq]
      fin_cases j <;> norm_num [observe_mixture, response, bitSign, cfnKernel, Fin.sum_univ_two]

/-- `thm:collision` This excludes exact decoding from the population vector. It makes no
    assertion about methods using the full site law or sampling fluctuations. -/
theorem no_pair_summary_decoder {Y : Type*} (f : (Pair → ℝ) → Y)
    {triangleLabel cycleLabel : Y} (h : triangleLabel ≠ cycleLabel) :
    ¬ (f triangleWitnessCorrelations = triangleLabel ∧
      f sunletWitnessCorrelations = cycleLabel) := by
  rintro ⟨ht,hc⟩
  apply h
  calc
    triangleLabel = f triangleWitnessCorrelations := ht.symm
    _ = f sunletWitnessCorrelations := congrArg f pair_summary_collision
    _ = cycleLabel := hc

/-- `thm:collision` The corresponding uniform-root JC pair kernels agree. The standard
    path-composition and mixture bridge is `jc_kernel_composition` and
    `jc_kernel_mixture`. -/
theorem jc_pair_marginal_collision (i : Pair) (x y : DNABase) :
    (1/4 : ℝ)*jcKernel (triangleWitnessCorrelations i) x y =
      (1/4 : ℝ)*jcKernel (sunletWitnessCorrelations i) x y := by
  rw [triangle_witness_correlations, sunlet_witness_correlations]

/-- `thm:collision` -/
theorem triangle_fourth_moment (a b c e g : ℝ) (p : Leaf → ℝ) :
    fourMoment (triangleLaw a b c e g p) = pendantFactor p*a := by
  rw [observe_four_eq, observe_triangle]
  norm_num [response, bitSign, cfnKernel, pendantFactor, Fin.sum_univ_two]; ring

/-- `thm:collision` -/
theorem triangle_fourth_is_cherry_product (a b c e g : ℝ) (p : Leaf → ℝ) :
    fourMoment (triangleLaw a b c e g p) =
      pairProducts (lawCorrelation (triangleLaw a b c e g p)) 0 := by
  rw [triangle_fourth_moment, triangle_product_formulas]
  norm_num

/-- `thm:collision` -/
theorem triangle_parity_score_nonpositive (a b c e g : ℝ) (p : Leaf → ℝ) :
    parityScore (fourMoment (triangleLaw a b c e g p))
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 0)
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 1)
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 2) ≤ 0 := by
  apply matched_product_score_nonpositive
  exact Or.inl (triangle_fourth_is_cherry_product a b c e g p)

/-- `thm:collision` -/
theorem fourth_swap_middle (L : Bit → Bit → Bit → Bit → ℝ) :
    fourMoment (swapMiddleLaw L) = fourMoment L := by
  norm_num [fourMoment, siteSign, bitSign, swapMiddleLaw, Fin.sum_univ_succ]; ring

/-- `thm:collision` -/
theorem collision_fourth_moments :
    fourMoment triangleWitnessLaw = 1/19600 ∧ fourMoment sunletWitnessLaw = 1/400 := by
  constructor
  · unfold triangleWitnessLaw
    rw [triangle_fourth_moment]
    norm_num [pendantFactor, triangleWitnessPendants]
  · unfold sunletWitnessLaw
    rw [fourth_swap_middle, literal_fourth_formula]
    norm_num [pendantFactor, fourthCore]

/-- `thm:collision` The collision concerns pair summaries. The full site laws are distinct. -/
theorem collision_site_laws_differ : triangleWitnessLaw ≠ sunletWitnessLaw := by
  intro h
  have hm := congrArg fourMoment h
  rw [collision_fourth_moments.1, collision_fourth_moments.2] at hm
  norm_num at hm

end FourCycleCalibration
