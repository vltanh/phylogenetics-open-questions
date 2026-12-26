import SpiderPCA.Defs

noncomputable section
namespace SpiderPCA

/-- A directed matching between two parametrized sets controls their distance functions. -/
theorem locus_residual_comparison {X W Z : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instNonemptyW : Nonempty W] [instNonemptyZ : Nonempty Z] (b : W → X) (c : Z → X) (x : X) (ρ : ℝ)
    (hmatch : ∀ z, ∃ w, dist (c z) (b w) ≤ ρ) :
    Metric.infDist x (Set.range b) ≤ Metric.infDist x (Set.range c) + ρ := by
  have hne : (Set.range c).Nonempty := Set.range_nonempty c
  have hsub : Metric.infDist x (Set.range b) - ρ ≤ Metric.infDist x (Set.range c) := by
    apply (Metric.le_infDist hne).2
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := hmatch z
    have h₁ := Metric.infDist_le_dist_of_mem (x := x) (s := Set.range b) ⟨w, rfl⟩
    have h₂ := dist_triangle x (c z) (b w)
    linarith
  linarith

/-- In particular, paired vertex perturbations inherited by barycenters control whole loci. -/
theorem locus_hausdorff_bound {X W : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (b c : W → X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmatch : ∀ w, dist (b w) (c w) ≤ δ) :
    Metric.hausdorffDist (Set.range b) (Set.range c) ≤ δ := by
  apply Metric.hausdorffDist_le_of_mem_dist hδ
  · rintro _ ⟨w, rfl⟩
    exact ⟨c w, ⟨w, rfl⟩, hmatch w⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨b w, ⟨w, rfl⟩, by simpa [dist_comm] using hmatch w⟩

lemma square_error_bound {a b D ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haD : a ≤ D) (hbD : b ≤ D) (hρ : 0 ≤ ρ) (hab : |a - b| ≤ ρ) :
    |a ^ 2 - b ^ 2| ≤ 2 * D * ρ := by
  calc
    |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
      rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
        abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    _ ≤ ρ * (2 * D) := mul_le_mul hab (by linarith) (add_nonneg ha hb) hρ
    _ = 2 * D * ρ := by ring

/-- Projection-loss stability needs neither a unique projection nor a convex locus. -/
theorem locus_loss_stability {X W Z : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instNonemptyW : Nonempty W] [instNonemptyZ : Nonempty Z] (b : W → X) (c : Z → X) (x : X)
    {D ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ w, dist x (b w) ≤ D) (hc : ∀ z, dist x (c z) ≤ D)
    (hbc : ∀ w, ∃ z, dist (b w) (c z) ≤ ρ)
    (hcb : ∀ z, ∃ w, dist (c z) (b w) ≤ ρ) :
    |locusLoss b x - locusLoss c x| ≤ 2 * D * ρ := by
  have h₁ := locus_residual_comparison b c x ρ hcb
  have h₂ := locus_residual_comparison c b x ρ hbc
  have hbd : Metric.infDist x (Set.range b) ≤ D := by
    let w : W := Classical.choice inferInstance
    exact (Metric.infDist_le_dist_of_mem (x := x) (Set.mem_range_self w : b w ∈ Set.range b)).trans (hb w)
  have hcd : Metric.infDist x (Set.range c) ≤ D := by
    let z : Z := Classical.choice inferInstance
    exact (Metric.infDist_le_dist_of_mem (x := x) (Set.mem_range_self z : c z ∈ Set.range c)).trans (hc z)
  exact square_error_bound Metric.infDist_nonneg Metric.infDist_nonneg hbd hcd hρ
    (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The weighted barycenter objective is 4S-Lipschitz on a ball of radius S. -/
theorem weighted_objective_lipschitz {X I : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X] [instFintypeI : Fintype I]
    (w : I → ℝ) (v : I → X) (o z y : X) {S : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hv : ∀ i, dist (v i) o ≤ S) (hz : dist z o ≤ S) (hy : dist y o ≤ S) :
    |(∑ i, w i * dist z (v i) ^ 2) - (∑ i, w i * dist y (v i) ^ 2)| ≤
      4 * S * dist z y := by
  have hpoint (i : I) : |dist z (v i) ^ 2 - dist y (v i) ^ 2| ≤ 4 * S * dist z y := by
    have hzv : dist z (v i) ≤ 2 * S := by
      have h := dist_triangle z o (v i)
      rw [dist_comm o (v i)] at h
      have hv' := hv i
      linarith
    have hyv : dist y (v i) ≤ 2 * S := by
      have h := dist_triangle y o (v i)
      rw [dist_comm o (v i)] at h
      have hv' := hv i
      linarith
    have hdiff : |dist z (v i) - dist y (v i)| ≤ dist z y := by
      have h₁ := dist_triangle z y (v i)
      have h₂ := dist_triangle y z (v i)
      rw [dist_comm y z] at h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h := square_error_bound dist_nonneg dist_nonneg hzv hyv dist_nonneg hdiff
    nlinarith
  calc
    _ = |∑ i, w i * (dist z (v i) ^ 2 - dist y (v i) ^ 2)| := by
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |w i * (dist z (v i) ^ 2 - dist y (v i) ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |dist z (v i) ^ 2 - dist y (v i) ^ 2| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * (4 * S * dist z y) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i))
    _ = 4 * S * dist z y := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A finite spatial minimization converts a Lipschitz objective error into a squared
distance error using the CAT(0) barycenter variance inequality. -/
theorem barycenter_net_certificate {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (F : X → ℝ) (b near best : X) {L h β : ℝ} (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hvariance : dist best b ^ 2 ≤ F best - F b)
    (hnear : dist near b ≤ h) (hlip : F near - F b ≤ L * dist near b)
    (hbest : F best ≤ F near) (hmesh : L * h ≤ β ^ 2) :
    dist best b ≤ β := by
  have hmul : L * dist near b ≤ L * h := mul_le_mul_of_nonneg_left hnear hL
  have hdist := dist_nonneg (x := best) (y := b)
  nlinarith

/-- Combining a simplex net with certified approximate barycenters gives two-sided
matching of the full locus and a finite set. -/
theorem approximate_locus_matching {X W G : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (b : W → X) (weights : G → W) (approx : G → X) {κ β : ℝ}
    (hκ : 0 ≤ κ)
    (hnet : ∀ w, ∃ g, dist (b w) (b (weights g)) ≤ κ)
    (happrox : ∀ g, dist (approx g) (b (weights g)) ≤ β) :
    (∀ w, ∃ g, dist (b w) (approx g) ≤ κ + β) ∧
    (∀ g, ∃ w, dist (approx g) (b w) ≤ κ + β) := by
  constructor
  · intro w
    obtain ⟨g, hg⟩ := hnet w
    refine ⟨g, ?_⟩
    have htri := dist_triangle (b w) (b (weights g)) (approx g)
    have he := happrox g
    rw [dist_comm (approx g) (b (weights g))] at he
    linarith
  · intro g
    exact ⟨weights g, (happrox g).trans (by linarith)⟩

/-- Shrinking a candidate to a subset which retains all projections preserves loss. -/
theorem trimming_preserves_loss {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    (S T : Set X) (π : X → X) (x : X) (hsub : T ⊆ S)
    (hproj : π x ∈ T) (hnearest : dist x (π x) = Metric.infDist x S) :
    Metric.infDist x T = Metric.infDist x S := by
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hproj).trans_eq hnearest
  · exact Metric.infDist_le_infDist_of_subset hsub ⟨π x, hproj⟩

/-- Bounded population risk and nonexpansive projection locate every projected support
point in the ball of radius 3R. CAT(0) segment projection supplies the hypotheses. -/
theorem projection_three_radius_bound {X : Type*} [instPseudoMetricSpaceX : PseudoMetricSpace X]
    [instMeasurableSpaceX : MeasurableSpace X] (μ : MeasureTheory.Measure X) [instIsProbabilityMeasureμ : MeasureTheory.IsProbabilityMeasure μ]
    (S : Set X) (π : X → X) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hsupport : ∀ᵐ x ∂μ, dist x o ≤ R)
    (hint : MeasureTheory.Integrable (fun x => (Metric.infDist x S) ^ 2) μ)
    (hrisk : (∫ x, (Metric.infDist x S) ^ 2 ∂μ) ≤ R ^ 2)
    (hnearest : dist o (π o) = Metric.infDist o S)
    (hnonexp : ∀ x, dist (π x) (π o) ≤ dist x o) :
    ∀ x, dist x o ≤ R → dist (π x) o ≤ 3 * R := by
  let a := Metric.infDist o S
  have hpoint : ∀ᵐ x ∂μ, (max (a - R) 0) ^ 2 ≤ (Metric.infDist x S) ^ 2 := by
    filter_upwards [hsupport] with x hx
    have htri := Metric.infDist_le_infDist_add_dist (x := o) (y := x) (s := S)
    rw [dist_comm o x] at htri
    have hr0 : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
    have hm : max (a - R) 0 ≤ Metric.infDist x S := max_le (by dsimp [a]; linarith) hr0
    have hm0 : 0 ≤ max (a - R) 0 := le_max_right _ _
    nlinarith
  have hlower : (max (a - R) 0) ^ 2 ≤ ∫ x, (Metric.infDist x S) ^ 2 ∂μ := by
    simpa using MeasureTheory.integral_mono_ae
      (MeasureTheory.integrable_const ((max (a - R) 0) ^ 2)) hint hpoint
  have hm0 : 0 ≤ max (a - R) 0 := le_max_right _ _
  have hmR : max (a - R) 0 ≤ R := by nlinarith
  have hmax := le_max_left (a - R) 0
  have ha : a ≤ 2 * R := by linarith
  intro x hx
  have htri := dist_triangle (π x) (π o) o
  have hcontr := hnonexp x
  have horigin : dist (π o) o = a := by simpa [a, dist_comm] using hnearest
  rw [horigin] at htri
  linarith

/-- Compact reduction proves existence without assuming an unconstrained optimizer. -/
theorem compact_reduction_attains {Θ : Type*} [instTopologicalSpaceΘ : TopologicalSpace Θ]
    (K : Set Θ) (F : Θ → ℝ) (hK : IsCompact K) (hne : K.Nonempty)
    (hF : ContinuousOn F K) (hreduce : ∀ θ, ∃ v ∈ K, F v ≤ F θ) :
    ∃ v ∈ K, ∀ θ, F v ≤ F θ := by
  obtain ⟨v, hvK, hv⟩ := hK.exists_isMinOn hne hF
  refine ⟨v, hvK, ?_⟩
  intro θ
  obtain ⟨w, hwK, hw⟩ := hreduce θ
  exact (isMinOn_iff.mp hv w hwK).trans hw

end SpiderPCA
