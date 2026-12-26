module

public import CorpetCycle.Main

@[expose] public section

namespace CorpetCycle.Uniform

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

@[simp] lemma eval_parameters (f : Feature) :
    eval f parameters = (integerScore f : ℝ) := by
  simp [eval, parameters, integerScore, Int.cast_sum, Int.cast_mul]

/-- The seven merge certificates include the transient from exact initialization. -/
theorem exact_certificates : ∀ c ∈ certificates, ExactMerge c.1 c.2.1 c.2.2 := by
  intro c hc
  fin_cases hc
  all_goals
    unfold ExactMerge
    constructor
    · decide +kernel
    · apply trace_forall_of_all
      decide +kernel

theorem exact_initial_certificates : ∀ p ∈ pairs 4, ExactInitial p.1 p.2 := by
  intro p hp
  fin_cases hp
  all_goals
    unfold ExactInitial
    constructor
    · apply trace_exists_of_any
      decide +kernel
    · apply trace_forall_of_all
      decide +kernel

lemma align_of_exact {P Q : Profile} {t : Trace} (h : ExactMerge P Q t) :
    align parameters P Q = mergeTrace P Q t := by
  have ht : optimalTrace parameters P Q = t := by
    unfold optimalTrace
    rw [chooseMax_eq_of_strict _ h.1]
    · rfl
    · intro u hu hne
      simp only [eval_parameters]
      exact_mod_cast h.2 u hu hne
  simp only [align, ht]

lemma exact_initial_score {i j : ℕ} (h : ExactInitial i j) :
    pairOptimum i j = (initialValue i j : ℝ) := by
  obtain ⟨t,ht,hval⟩ := h.1
  let score := fun u => eval (traceFeature (profile i) (profile j) u) parameters
  cases hx : chooseMax score (traces (profile i).length (profile j).length) with
  | none =>
      have he := (chooseMax_none score _).mp hx
      simp only [he, List.not_mem_nil] at ht
  | some u =>
      have hu := chooseMax_mem score hx
      have hlow := chooseMax_upper score hx t ht
      have hupp := h.2 u hu
      have htval : score t = (initialValue i j : ℝ) := by
        simp [score,hval]
      have huval : score u = (initialValue i j : ℝ) := by
        rw [htval] at hlow
        have hupper : score u ≤ (initialValue i j : ℝ) := by
          simp only [score,eval_parameters]
          exact_mod_cast hupp
        exact le_antisymm hupper hlow
      change score ((chooseMax score (traces (profile i).length (profile j).length)).getD []) = _
      simpa only [hx,Option.getD_some] using huval

lemma progressive_values :
    canonical startTree (progressive startTree) = alignmentV ∧
    canonical treeU (progressive treeU) = alignmentU ∧
    canonical treeV (progressive treeV) = alignmentV := by
  have h01 := align_of_exact (exact_certificates (profile 0,profile 1,t01) (by decide))
  have h012 := align_of_exact (exact_certificates (p01,profile 2,t012) (by decide))
  have hS := align_of_exact (exact_certificates (p012,profile 3,tStart) (by decide))
  have h23 := align_of_exact (exact_certificates (profile 2,profile 3,t23) (by decide))
  have hU := align_of_exact (exact_certificates (p01,p23,tU) (by decide))
  have h013 := align_of_exact (exact_certificates (p01,profile 3,t013) (by decide))
  have hV := align_of_exact (exact_certificates (p013,profile 2,tV) (by decide))
  change align parameters (profile 0) (profile 1) = p01 at h01
  change align parameters p01 (profile 2) = p012 at h012
  change align parameters p012 (profile 3) = rawStart at hS
  change align parameters (profile 2) (profile 3) = p23 at h23
  change align parameters p01 p23 = rawU at hU
  change align parameters p01 (profile 3) = p013 at h013
  change align parameters p013 (profile 2) = rawV at hV
  constructor
  · simp only [startTree,cherry,progressive,h01,h012,hS]
    decide
  constructor
  · simp only [treeU,cherry,progressive,h01,h23,hU]
    decide
  · simp only [treeV,cherry,progressive,h01,h013,hV]
    decide

/-- Strictness of every non-forced guide choice in the uniform run. -/
theorem uniform_guide_strict :
    (∀ p ∈ pairs 4, p ≠ (0,1) → initialValue p.1 p.2 < initialValue 0 1) ∧
    (∀ p ∈ pairs 4, p ≠ (0,1) →
      integerScore (pairFeature alignmentU p.1 p.2) < integerScore (pairFeature alignmentU 0 1)) ∧
    (∀ p ∈ pairs 4, p ≠ (0,1) →
      integerScore (pairFeature alignmentV p.1 p.2) < integerScore (pairFeature alignmentV 0 1)) ∧
    initialValue 0 3 + initialValue 1 3 < initialValue 0 2 + initialValue 1 2 ∧
    2 * initialValue 2 3 < initialValue 0 2 + initialValue 1 2 ∧
    integerScore (pairFeature alignmentU 0 2) + integerScore (pairFeature alignmentU 1 2) <
      integerScore (pairFeature alignmentU 0 3) + integerScore (pairFeature alignmentU 1 3) ∧
    2 * integerScore (pairFeature alignmentU 2 3) <
      integerScore (pairFeature alignmentU 0 3) + integerScore (pairFeature alignmentU 1 3) ∧
    integerScore (pairFeature alignmentV 0 2) + integerScore (pairFeature alignmentV 1 2) <
      2 * integerScore (pairFeature alignmentV 2 3) ∧
    integerScore (pairFeature alignmentV 0 3) + integerScore (pairFeature alignmentV 1 3) <
      2 * integerScore (pairFeature alignmentV 2 3) := by
  decide

private theorem guide_after_01 (s : ℕ → ℕ → ℝ)
    (hfirst : ∀ p ∈ pairs 4, p ≠ (0,1) → s p.1 p.2 < s 0 1)
    (winner : Cell) (hw : winner ∈ pairs 3)
    (hsecond : ∀ p ∈ pairs 3, p ≠ winner →
      clusterScore s [cherry, .leaf 2, .leaf 3] p <
        clusterScore s [cherry, .leaf 2, .leaf 3] winner) :
    guide s = agglomerate s 1 (mergeClusters [cherry, .leaf 2, .leaf 3] winner) := by
  have ha : chooseMax (clusterScore s initialClusters) (pairs initialClusters.length) =
      some (0,1) := by
    apply chooseMax_eq_of_strict
    · decide
    · intro p hp hne
      have hh := hfirst p hp hne
      change p ∈ [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [clusterScore, initialClusters, leaves] using hh
  have hb : chooseMax (clusterScore s [cherry, .leaf 2, .leaf 3])
      (pairs ([cherry, .leaf 2, .leaf 3] : List Tree).length) = some winner :=
    chooseMax_eq_of_strict _ hw hsecond
  rw [guide, agglomerate, ha]
  change agglomerate s 2 [cherry, .leaf 2, .leaf 3] = _
  rw [agglomerate, hb]

lemma uniform_initialization : initialTree = startTree := by
  have h01 := exact_initial_score (exact_initial_certificates (0,1) (by decide))
  have h02 := exact_initial_score (exact_initial_certificates (0,2) (by decide))
  have h03 := exact_initial_score (exact_initial_certificates (0,3) (by decide))
  have h12 := exact_initial_score (exact_initial_certificates (1,2) (by decide))
  have h13 := exact_initial_score (exact_initial_certificates (1,3) (by decide))
  have h23 := exact_initial_score (exact_initial_certificates (2,3) (by decide))
  norm_num [initialValue] at h01 h02 h03 h12 h13 h23
  unfold initialTree
  calc
    _ = agglomerate pairOptimum 1 (mergeClusters [cherry, .leaf 2, .leaf 3] (0,1)) := by
      refine guide_after_01 pairOptimum ?_ (0,1) (by decide) ?_
      · intro p hp hne
        change p ∈ [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        all_goals norm_num [h01, h02, h03, h12, h13, h23]
      · intro p hp hne
        change p ∈ [(0,1),(0,2),(1,2)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact (hne rfl).elim
        all_goals norm_num [clusterScore, cherry, leaves, h02, h03, h12, h13, h23]
    _ = startTree := agglomerate_two pairOptimum _ _

lemma guide_values :
    guide (fun i j => eval (pairFeature alignmentU i j) parameters) = treeV ∧
    guide (fun i j => eval (pairFeature alignmentV i j) parameters) = treeU := by
  obtain ⟨_, hU, hV, _, _, hU02, hU23, hV02, hV03⟩ := uniform_guide_strict
  let u i j := eval (pairFeature alignmentU i j) parameters
  let v i j := eval (pairFeature alignmentV i j) parameters
  change guide u = treeV ∧ guide v = treeU
  have hu : ∀ p ∈ pairs 4, p ≠ (0,1) → u p.1 p.2 < u 0 1 := by
    intro p hp hn
    simp only [u, eval_parameters]
    exact_mod_cast hU p hp hn
  have hv : ∀ p ∈ pairs 4, p ≠ (0,1) → v p.1 p.2 < v 0 1 := by
    intro p hp hn
    simp only [v, eval_parameters]
    exact_mod_cast hV p hp hn
  constructor
  · calc
      _ = agglomerate u 1 (mergeClusters [cherry, .leaf 2, .leaf 3] (0,2)) := by
        apply guide_after_01 u hu _ (by decide)
        intro p hp hn
        change p ∈ [(0,1),(0,2),(1,2)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · have h : u 0 2 + u 1 2 < u 0 3 + u 1 3 := by
            simp only [u, eval_parameters]
            exact_mod_cast hU02
          simp [clusterScore, cherry, leaves]
          linarith
        · exact (hn rfl).elim
        · have h : 2 * u 2 3 < u 0 3 + u 1 3 := by
            simp only [u, eval_parameters]
            exact_mod_cast hU23
          simp [clusterScore, cherry, leaves]
          linarith
      _ = treeV := agglomerate_two u _ _
  · calc
      _ = agglomerate v 1 (mergeClusters [cherry, .leaf 2, .leaf 3] (1,2)) := by
        apply guide_after_01 v hv _ (by decide)
        intro p hp hn
        change p ∈ [(0,1),(0,2),(1,2)] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · have h : v 0 2 + v 1 2 < 2 * v 2 3 := by
            simp only [v, eval_parameters]
            exact_mod_cast hV02
          simp [clusterScore, cherry, leaves]
          linarith
        · have h : v 0 3 + v 1 3 < 2 * v 2 3 := by
            simp only [v, eval_parameters]
            exact_mod_cast hV03
          simp [clusterScore, cherry, leaves]
          linarith
        · exact (hn rfl).elim
      _ = treeU := agglomerate_two v _ _

/-- Paper Theorem 2: uniform match 11, mismatch 1, gap 14 already gives a
    two-cycle, reached after one step from exact pairwise initialization. -/
theorem uniform_cycle :
    initialTree = startTree ∧ next startTree = treeU ∧
    next treeU = treeV ∧ next treeV = treeU ∧ treeU ≠ treeV := by
  refine ⟨uniform_initialization, ?_, ?_, ?_, ?_⟩
  · simpa only [next,progressive_values.1] using guide_values.2
  · simpa only [next,progressive_values.2.1] using guide_values.1
  · simpa only [next,progressive_values.2.2] using guide_values.2
  · decide

/-- The ordinary score rises from 151 to 164 and then falls back to 151. -/
theorem uniform_scores :
    sumPairs parameters alignmentU = 164 ∧ sumPairs parameters alignmentV = 151 := by
  have hu : ((pairs 4).map fun p => integerScore (pairFeature alignmentU p.1 p.2)).sum = 164 := by
    decide +kernel
  have hv : ((pairs 4).map fun p => integerScore (pairFeature alignmentV p.1 p.2)).sum = 151 := by
    decide +kernel
  simp [sumPairs_of_integer parameters integerScore eval_parameters, hu, hv]

end CorpetCycle.Uniform
