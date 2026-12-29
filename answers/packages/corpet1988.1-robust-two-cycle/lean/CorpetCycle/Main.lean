module

public import CorpetCycle.Certificates
public import CorpetCycle.Clustering

@[expose] public section

namespace CorpetCycle

private theorem merge23 {θ : Parameters} (hθ : InBox θ) :
    align θ (sequenceProfile 2) (sequenceProfile 3) = p23 := by
  have h := merge_certificates (sequenceProfile 2,sequenceProfile 3,t23) (by decide)
  simp only [align, optimalTrace_of_certificate hθ h, p23]

private theorem merge023 {θ : Parameters} (hθ : InBox θ) :
    align θ (sequenceProfile 0) p23 = p023 := by
  have h := merge_certificates (sequenceProfile 0,p23,t023) (by decide)
  simp only [align, optimalTrace_of_certificate hθ h, p023]

private theorem mergeA {θ : Parameters} (hθ : InBox θ) :
    align θ p023 (sequenceProfile 1) = rawA := by
  have h := merge_certificates (p023,sequenceProfile 1,tA) (by decide)
  simp only [align, optimalTrace_of_certificate hθ h, rawA]

private theorem merge123 {θ : Parameters} (hθ : InBox θ) :
    align θ (sequenceProfile 1) p23 = p123 := by
  have h := merge_certificates (sequenceProfile 1,p23,t123) (by decide)
  simp only [align, optimalTrace_of_certificate hθ h, p123]

private theorem mergeB {θ : Parameters} (hθ : InBox θ) :
    align θ (sequenceProfile 0) p123 = rawB := by
  have h := merge_certificates (sequenceProfile 0,p123,tB) (by decide)
  simp only [align, optimalTrace_of_certificate hθ h, rawB]

/-- Paper Theorem 1(a): the two displayed row alignments hold throughout the box. -/
theorem robust_alignments {θ : Parameters} (hθ : InBox θ) :
    canonical treeA (progressive θ treeA) = alignmentA ∧
    canonical treeB (progressive θ treeB) = alignmentB := by
  have ha : progressive θ treeA = rawA := by
    simp only [treeA, cherry, progressive]
    rw [merge23 hθ, merge023 hθ, mergeA hθ]
  have hb : progressive θ treeB = rawB := by
    simp only [treeB, cherry, progressive]
    rw [merge23 hθ, merge123 hθ, mergeB hθ]
  rw [ha, hb]
  exact reconstructed_alignments

/-- Paper Theorem 1(b): exact pairwise initialization enters the cycle. The
    two tied paths for the first pair have the same feature vector. -/
theorem robust_initialization {θ : Parameters} (hθ : InBox θ) : initialTree θ = treeA := by
  have h01 := initial_optimum_of_certificate hθ
    (initial_certificates (0,1) (by decide))
  have h02 := initial_optimum_of_certificate hθ
    (initial_certificates (0,2) (by decide))
  have h03 := initial_optimum_of_certificate hθ
    (initial_certificates (0,3) (by decide))
  have h12 := initial_optimum_of_certificate hθ
    (initial_certificates (1,2) (by decide))
  have h13 := initial_optimum_of_certificate hθ
    (initial_certificates (1,3) (by decide))
  have h23 := initial_optimum_of_certificate hθ
    (initial_certificates (2,3) (by decide))
  unfold initialTree
  apply guide_A
  · intro p hp hne
    have hh := dominance_sound hθ (guide_certificates.1.1 p hp hne)
    change p ∈ [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa only [h01,h02,h03,h12,h13,h23] using hh
  · rw [h01,h02,h03]
    have hh := dominance_sound hθ guide_certificates.1.2.2
    simp only [eval_add] at hh
    linarith
  · rw [h12,h13,h02,h03]
    have hh := dominance_sound hθ guide_certificates.1.2.1
    simp only [eval_add] at hh
    linarith

/-- Paper Theorem 1(c): the literal iteration has a strict two-cycle. -/
theorem robust_cycle {θ : Parameters} (hθ : InBox θ) :
    next θ treeA = treeB ∧ next θ treeB = treeA := by
  constructor
  · simp only [next, (robust_alignments hθ).1]
    exact guide_B_of_certificate hθ guide_certificates.2.1
  · simp only [next, (robust_alignments hθ).2]
    exact guide_A_of_certificate hθ guide_certificates.2.2

/-- Paper Corollary 1: exact initialization alternates forever. -/
theorem orbit_alternates {θ : Parameters} (hθ : InBox θ) (n : ℕ) :
    orbit θ (2*n) = treeA ∧ orbit θ (2*n+1) = treeB := by
  induction n with
  | zero =>
      constructor
      · simpa [orbit] using robust_initialization hθ
      · simpa [orbit, robust_initialization hθ] using (robust_cycle hθ).1
  | succ n ih =>
      have heven : orbit θ (2*(n+1)) = treeA := by
        rw [show 2*(n+1) = (2*n+1)+1 by omega, orbit, ih.2]
        exact (robust_cycle hθ).2
      exact ⟨heven, by rw [orbit, heven]; exact (robust_cycle hθ).1⟩

/-- Paper Corollary 1: stopping only when consecutive trees agree does not stop. -/
theorem not_eventually_constant {θ : Parameters} (hθ : InBox θ) :
    ¬∃ N t, ∀ n ≥ N, orbit θ n = t := by
  rintro ⟨N,t,ht⟩
  have ha := ht (2*N) (by omega)
  have hb := ht (2*N+1) (by omega)
  rw [(orbit_alternates hθ N).1] at ha
  rw [(orbit_alternates hθ N).2] at hb
  exact trees_distinct (ha.trans hb.symm)

/-- Paper Corollary 2: no strictly increasing scalar potential can govern all
    nonstationary updates of this procedure. Decreasing potentials are excluded
    by applying this statement to the negated scalar. -/
theorem no_strict_potential {θ : Parameters} (hθ : InBox θ) :
    ¬∃ V : Tree → ℝ, ∀ t, next θ t ≠ t → V t < V (next θ t) := by
  rintro ⟨V,hV⟩
  have hab := (robust_cycle hθ).1
  have hba := (robust_cycle hθ).2
  have ha := hV treeA (by rw [hab]; exact Ne.symm trees_distinct)
  have hb := hV treeB (by rw [hba]; exact trees_distinct)
  rw [hab] at ha
  rw [hba] at hb
  exact (lt_asymm ha hb)

/-- The same obstruction excludes strictly decreasing potentials. -/
theorem no_strict_decreasing_potential {θ : Parameters} (hθ : InBox θ) :
    ¬∃ V : Tree → ℝ, ∀ t, next θ t ≠ t → V (next θ t) < V t := by
  rintro ⟨V,hV⟩
  apply no_strict_potential hθ
  refine ⟨fun t => -V t, ?_⟩
  intro t ht
  exact neg_lt_neg (hV t ht)

theorem sumPairs_of_integer (θ : Parameters) (score : Feature → ℤ)
    (hscore : ∀ f, eval f θ = (score f : ℝ)) (P : Profile) :
    sumPairs θ P = (((pairs 4).map fun p => score (pairFeature P p.1 p.2)).sum : ℤ) := by
  simp [sumPairs, hscore, Function.comp_def]

/-- Paper Corollary 3: the actual sum-of-pairs score drops by 38 at the center. -/
theorem center_score_drop :
    sumPairs centerParameters alignmentA = 417 ∧
    sumPairs centerParameters alignmentB = 379 ∧
    sumPairs centerParameters alignmentB < sumPairs centerParameters alignmentA := by
  simp only [sumPairs_of_integer centerParameters centerScore eval_center,
    center_certificate_values.2.2.1, center_certificate_values.2.2.2]
  norm_num

/-- Paper Proposition 1: the radius 4/5 is sharp for preserving every strict
    guide-tree comparison of these two displayed alignments. -/
theorem boundary_tie :
    (∀ i, |boundaryParameters i - (center i : ℝ)| ≤ (4:ℝ)/5) ∧
    eval (pairFeature alignmentA 0 2 + pairFeature alignmentA 0 3) boundaryParameters =
    eval (pairFeature alignmentA 1 2 + pairFeature alignmentA 1 3) boundaryParameters := by
  constructor
  · intro i
    fin_cases i <;> norm_num [boundaryParameters,center]
  · norm_num [eval_add, eval, pairFeature, projectedColumns, internalColumns, pairFeatureRuns, alignmentA,
      boundaryParameters, residueFeature, gapFeature, Fin.sum_univ_succ]

end CorpetCycle
