import NJRadius.Linear
import NJRadius.Coverage.Five
import NJRadius.Coverage.Caterpillar
import NJRadius.Coverage.Balanced
import NJRadius.Coverage.FirstFive
import NJRadius.Coverage.FirstCaterpillar
import NJRadius.Coverage.FirstBalanced

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace NJRadius

/-- Complete finite coverage of the actual five-taxon NJ recurrences. -/
theorem five_coverage :
    ∀ i : Fin (allTraces 5 2).length,
      correct 5 fiveSplits ((allTraces 5 2)[i]) ∨
      Certificate 5 fiveSplits (4/3) ((allTraces 5 2)[i]) (fiveWitness i) := by
  exact FiveCoverage.covers

/-- Complete finite coverage for the six-taxon caterpillar. -/
theorem caterpillar_coverage :
    ∀ i : Fin (allTraces 6 3).length,
      correct 6 caterpillarSplits ((allTraces 6 3)[i]) ∨
      Certificate 6 caterpillarSplits (16/11) ((allTraces 6 3)[i])
        (caterpillarWitness i) := by
  exact CaterpillarCoverage.covers

/-- Complete finite coverage for the balanced six-taxon tree. -/
theorem balanced_coverage :
    ∀ i : Fin (allTraces 6 3).length,
      correct 6 balancedSplits ((allTraces 6 3)[i]) ∨
      Certificate 6 balancedSplits (16/9) ((allTraces 6 3)[i])
        (balancedWitness i) := by
  exact BalancedCoverage.covers

/-- Lemma 2, five-taxon first-selection certificate coverage. -/
theorem first_five_coverage :
    ∀ i : Fin (allTraces 5 1).length,
      correct 5 fiveSplits ((allTraces 5 1)[i]) ∨
      Certificate 5 fiveSplits (8/3) ((allTraces 5 1)[i])
        (firstFiveWitness i) := by
  exact FirstFiveCoverage.covers

/-- Lemma 2, six-taxon caterpillar first-selection certificate coverage. -/
theorem first_caterpillar_coverage :
    ∀ i : Fin (allTraces 6 1).length,
      correct 6 caterpillarSplits ((allTraces 6 1)[i]) ∨
      Certificate 6 caterpillarSplits (12/5) ((allTraces 6 1)[i])
        (firstCaterpillarWitness i) := by
  exact FirstCaterpillarCoverage.covers

/-- Lemma 2, six-taxon balanced first-selection certificate coverage. -/
theorem first_balanced_coverage :
    ∀ i : Fin (allTraces 6 1).length,
      correct 6 balancedSplits ((allTraces 6 1)[i]) ∨
      Certificate 6 balancedSplits (48/11) ((allTraces 6 1)[i])
        (firstBalancedWitness i) := by
  exact FirstBalancedCoverage.covers

/-- Lemma 2: the complete five-taxon first-selection lower bound. -/
theorem first_five_lower (l p : ℕ → ℝ) (e : Data 5)
    (i : Fin (allTraces 5 1).length)
    (hl : ∀ t ∈ Finset.range fiveSplits.length, 1 ≤ l t)
    (hbad : ¬ correct 5 fiveSplits ((allTraces 5 1)[i]))
    (hrun : admissible 5 ((allTraces 5 1)[i])
      (fun k => model 5 fiveSplits l p k + e k)) :
    (8/3 : ℝ) ≤ normSq e := by
  rcases first_five_coverage i with hg | hc
  · exact False.elim (hbad hg)
  · simpa using certificate_lower_bound fiveSplits (8/3) _ _ l p e hc hl hrun

/-- Lemma 2: the complete six-taxon caterpillar first-selection lower bound. -/
theorem first_caterpillar_lower (l p : ℕ → ℝ) (e : Data 6)
    (i : Fin (allTraces 6 1).length)
    (hl : ∀ t ∈ Finset.range caterpillarSplits.length, 1 ≤ l t)
    (hbad : ¬ correct 6 caterpillarSplits ((allTraces 6 1)[i]))
    (hrun : admissible 6 ((allTraces 6 1)[i])
      (fun k => model 6 caterpillarSplits l p k + e k)) :
    (12/5 : ℝ) ≤ normSq e := by
  rcases first_caterpillar_coverage i with hg | hc
  · exact False.elim (hbad hg)
  · simpa using certificate_lower_bound caterpillarSplits (12/5) _ _ l p e hc hl hrun

/-- Lemma 2: the complete balanced six-taxon first-selection lower bound. -/
theorem first_balanced_lower (l p : ℕ → ℝ) (e : Data 6)
    (i : Fin (allTraces 6 1).length)
    (hl : ∀ t ∈ Finset.range balancedSplits.length, 1 ≤ l t)
    (hbad : ¬ correct 6 balancedSplits ((allTraces 6 1)[i]))
    (hrun : admissible 6 ((allTraces 6 1)[i])
      (fun k => model 6 balancedSplits l p k + e k)) :
    (48/11 : ℝ) ≤ normSq e := by
  rcases first_balanced_coverage i with hg | hc
  · exact False.elim (hbad hg)
  · simpa using certificate_lower_bound balancedSplits (48/11) _ _ l p e hc hl hrun

/-- An error on the five-taxon boundary admits a wrong complete NJ trace. -/
theorem five_witness :
    RationalWitness 5 fiveSplits (4/3) fiveTrace fiveError := by
  refine ⟨⟨⟨0, by decide +kernel⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- An error on the caterpillar boundary admits a wrong complete NJ trace. -/
theorem caterpillar_witness :
    RationalWitness 6 caterpillarSplits (16/11) caterpillarTrace caterpillarError := by
  refine ⟨⟨⟨895, by decide +kernel⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

/-- An error on the balanced-tree boundary admits a wrong complete NJ trace. -/
theorem balanced_witness :
    RationalWitness 6 balancedSplits (16/9) balancedTrace balancedError := by
  refine ⟨⟨⟨583, by decide +kernel⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

lemma dot_cast {n : ℕ} (a b : Vec n) :
    dot a (fun k => (b k : ℝ)) = (qdot a b : ℝ) := by
  simp [dot, qdot]

lemma normSq_cast {n : ℕ} (a : Vec n) :
    normSq (fun k => (a k : ℝ)) = (qnormSq a : ℝ) := by
  simp [normSq, qnormSq]

lemma unitModel_cast (n : ℕ) (splits : List ℕ) (k : Fin (dimension n)) :
    model n splits (fun _ => 1) (fun _ => 1) k = (unitVector n splits k : ℝ) := by
  simp [model, unitVector]

lemma rational_admissible_cast {n : ℕ} (h : Trace) (x : Vec n)
    (hx : rationalAdmissible n h x) : admissible n h (fun k => (x k : ℝ)) := by
  intro j
  rw [dot_cast]
  exact_mod_cast hx j

/-- The finite certificate predicate implies the universal real-input safety statement. -/
theorem safe_of_coverage {n : ℕ} (splits : List ℕ) (r : ℚ)
    (witness : ℕ → Weights)
    (cover : ∀ i : Fin (allTraces n (n - 3)).length,
      correct n splits ((allTraces n (n - 3))[i]) ∨
      Certificate n splits r ((allTraces n (n - 3))[i]) (witness i)) :
    SafeSquared n splits (r : ℝ) := by
  intro l p e i hl _ _ herr hrun
  rcases cover i with hgood | hcert
  · exact hgood
  · have hb := certificate_lower_bound splits r _ _ l p e hcert hl hrun
    exact False.elim ((not_le_of_gt herr) hb)

/-- A rational boundary witness makes a proved safety bound greatest. -/
theorem greatest_of_safe_and_witness {n : ℕ} (splits : List ℕ) (r : ℚ)
    (h : Trace) (e : Vec n)
    (hsafe : SafeSquared n splits (r : ℝ))
    (hw : RationalWitness n splits r h e) :
    IsGreatest {s : ℝ | SafeSquared n splits s} (r : ℝ) := by
  refine ⟨hsafe, ?_⟩
  intro s hs
  by_contra hnot
  have hlt : (r : ℝ) < s := lt_of_not_ge hnot
  rcases hw with ⟨⟨i, hi⟩, hbad, hnorm, hpos, hrun, _⟩
  have he : normSq (fun k => (e k : ℝ)) < s := by
    rw [normSq_cast, hnorm]
    exact hlt
  have hinput : (fun k =>
      model n splits (fun _ => 1) (fun _ => 1) k + (e k : ℝ)) =
      (fun k => ((unitVector n splits k + e k : ℚ) : ℝ)) := by
    funext k
    rw [unitModel_cast]
    norm_cast
  have hnon : ∀ k,
      0 ≤ model n splits (fun _ => 1) (fun _ => 1) k + (e k : ℝ) := by
    intro k
    rw [unitModel_cast]
    have hk : (0 : ℝ) < ((unitVector n splits k + e k : ℚ) : ℝ) := by
      exact_mod_cast hpos k
    exact le_of_lt (by simpa using hk)
  have hrunReal : admissible n ((allTraces n (n - 3))[i])
      (fun k => model n splits (fun _ => 1) (fun _ => 1) k + (e k : ℝ)) := by
    rw [hi, hinput]
    exact rational_admissible_cast h _ hrun
  have hg := hs (fun _ => 1) (fun _ => 1) (fun k => (e k : ℝ)) i
    (by intros; norm_num) (by intros; norm_num) hnon he hrunReal
  rw [hi] at hg
  exact hbad hg

/-- Theorem 1, five taxa, in squared unordered-pair Euclidean norm. -/
theorem five_radius :
    IsGreatest {r : ℝ | SafeSquared 5 fiveSplits r} (4/3 : ℝ) := by
  simpa using greatest_of_safe_and_witness fiveSplits (4/3) fiveTrace fiveError
    (safe_of_coverage fiveSplits (4/3) fiveWitness five_coverage) five_witness

/-- Theorem 1, the six-taxon caterpillar. -/
theorem caterpillar_radius :
    IsGreatest {r : ℝ | SafeSquared 6 caterpillarSplits r} (16/11 : ℝ) := by
  simpa using greatest_of_safe_and_witness caterpillarSplits (16/11)
    caterpillarTrace caterpillarError
    (safe_of_coverage caterpillarSplits (16/11)
      caterpillarWitness caterpillar_coverage) caterpillar_witness

/-- Theorem 1, the six-taxon three-cherry tree. -/
theorem balanced_radius :
    IsGreatest {r : ℝ | SafeSquared 6 balancedSplits r} (16/9 : ℝ) := by
  simpa using greatest_of_safe_and_witness balancedSplits (16/9)
    balancedTrace balancedError
    (safe_of_coverage balancedSplits (16/9) balancedWitness balanced_coverage) balanced_witness

end NJRadius
