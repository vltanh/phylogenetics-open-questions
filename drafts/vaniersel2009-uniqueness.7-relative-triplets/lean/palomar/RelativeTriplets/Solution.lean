module
public import RelativeTriplets.Results
public section
namespace RelativeTripletsChallenge
open Finset
open scoped Classical BigOperators
open RelativeTriplets

/-- Theorem 1, published tree and level-one algorithms and exact constants. -/
theorem published_constants : tau 0 = 1/3 ∧ tau 1 = levelOne ∧
    (∀ n ≥ 3, levelOne < fraction 1 n) ∧ approximation 0 (1/3) ∧ approximation 1 levelOne := by
  exact RelativeTriplets.published_constants

/-- Theorem 1, polynomial approximation at every fixed level. -/
theorem constructive (k : ℕ) (e : ℝ) (he : 0 < e) :
    approximation k (tau k-e) := by
  exact RelativeTriplets.constructive k e he

/-- Lemma 2, constant-state marked-leaf compression. -/
theorem term_partition {s : ℕ} (A : Automaton s) (t : Term) (sel : Finset ℕ)
    (hd : t.leaves.Nodup) (hs : sel ⊆ t.leaves.toFinset)
    (η : ℝ) (hη : 0 < η ∧ η < 1) (hm : 2 ≤ η*sel.card) :
    compressed A t sel η := by
  exact RelativeTriplets.term_partition A t sel hd hs η hη hm

/-- Lemma 3, expected score under a prescribed random order for any fixed type bound. -/
theorem prescribed_order (k C : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ (η : ℝ), 0 < η ∧ η < 1 ∧ ∃ d ≥ 1,
    (∑ π : Equiv.Perm (Fin (3^d)), orderValue k C d η π) /
      (Fintype.card (Equiv.Perm (Fin (3^d))) : ℝ) ≤ tau k+e := by
  exact RelativeTriplets.prescribed_order k C e he

/-- Theorem 4, weighted tree-completeness and network-soundness reduction from satisfiability under UGC. -/
theorem weighted_gap (ugc : UGC) (k : ℕ) (e : ℝ) (he : 0 < e) :
    satGap codeW Weighted.valid (fun I => 1-e ≤ wopt 0 I) (fun I => wopt k I ≤ tau k+e) := by
  exact RelativeTriplets.weighted_gap ugc k e he

/-- Lemma 5, discrepancy of the dot-product sampler. -/
theorem rectangle (p : ℕ) [Fact p.Prime] (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (X Y Z : Finset (Vec p)) :
    |((X ×ˢ (Y ×ˢ Z)).filter (fun t => sampler p ⌊(p:ℝ)*w⌋₊ t.1 t.2.1)).card /
       ((p:ℝ)^4)^3 - w*(X.card*Y.card*Z.card : ℕ)/((p:ℝ)^4)^3| ≤ 2/(p:ℝ) := by
  exact RelativeTriplets.rectangle p w hw X Y Z

/-- Lemma 6, polynomial deterministic conversion to distinct unweighted triplets. -/
theorem distinct_observations (k : ℕ) (e : ℝ) (he : 0 < e ∧ e < 1) :
    ∃ f : Bits → Bits, polynomial f ∧ ∀ I : Weighted, I.valid → ∃ J : Instance,
      J.valid ∧ codeI J = f (codeW I) ∧ |opt k J-wopt k I| ≤ e ∧ |opt 0 J-wopt 0 I| ≤ e := by
  exact RelativeTriplets.distinct_observations k e he

/-- Corollary 7, distinct unweighted hardness at the full-profile threshold. -/
theorem unweighted_gap (ugc : UGC) (k : ℕ) (e : ℝ) (he : 0 < e) :
    satGap codeI Instance.valid (fun I => 1-e ≤ opt 0 I) (fun I => opt k I ≤ tau k+e) := by
  exact RelativeTriplets.unweighted_gap ugc k e he

/-- Corollary 7, supremum of polynomial-time ratios relative to optimum. -/
theorem optimal_ratio (ugc : UGC) (noSAT : ¬∃ f : Bits → Bits, polynomial f ∧
    ∀ F : CNF, (sat F ↔ f (codeF F) = [true])) (k : ℕ) :
    sSup {r : ℝ | approximation k r} = tau k := by
  exact RelativeTriplets.optimal_ratio ugc noSAT k

end RelativeTripletsChallenge
