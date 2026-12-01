module
public import RelativeTriplets.Defs
public section
namespace RelativeTriplets
open Finset
open scoped Classical BigOperators

theorem published_constants : tau 0 = 1/3 ∧ tau 1 = levelOne ∧
    (∀ n ≥ 3, levelOne < fraction 1 n) ∧ approximation 0 (1/3) ∧ approximation 1 levelOne := by
  sorry

theorem constructive (k : ℕ) (e : ℝ) (he : 0 < e) :
    approximation k (tau k-e) := by
  sorry

theorem term_partition {s : ℕ} (A : Automaton s) (t : Term) (sel : Finset ℕ)
    (hd : t.leaves.Nodup) (hs : sel ⊆ t.leaves.toFinset)
    (η : ℝ) (hη : 0 < η ∧ η < 1) (hm : 2 ≤ η*sel.card) :
    compressed A t sel η := by
  sorry

theorem prescribed_order (k C : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ (η : ℝ), 0 < η ∧ η < 1 ∧ ∃ d ≥ 1,
    (∑ π : Equiv.Perm (Fin (3^d)), orderValue k C d η π) /
      (Fintype.card (Equiv.Perm (Fin (3^d))) : ℝ) ≤ tau k+e := by
  sorry

theorem weighted_gap (ugc : UGC) (k : ℕ) (e : ℝ) (he : 0 < e) :
    satGap codeW Weighted.valid (fun I => 1-e ≤ wopt 0 I) (fun I => wopt k I ≤ tau k+e) := by
  sorry

theorem rectangle (p : ℕ) [Fact p.Prime] (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (X Y Z : Finset (Vec p)) :
    |((X ×ˢ (Y ×ˢ Z)).filter (fun t => sampler p ⌊(p:ℝ)*w⌋₊ t.1 t.2.1)).card /
       ((p:ℝ)^4)^3 - w*(X.card*Y.card*Z.card : ℕ)/((p:ℝ)^4)^3| ≤ 2/(p:ℝ) := by
  sorry

theorem distinct_observations (k : ℕ) (e : ℝ) (he : 0 < e ∧ e < 1) :
    ∃ f : Bits → Bits, polynomial f ∧ ∀ I : Weighted, I.valid → ∃ J : Instance,
      J.valid ∧ codeI J = f (codeW I) ∧ |opt k J-wopt k I| ≤ e ∧ |opt 0 J-wopt 0 I| ≤ e := by
  sorry

theorem unweighted_gap (ugc : UGC) (k : ℕ) (e : ℝ) (he : 0 < e) :
    satGap codeI Instance.valid (fun I => 1-e ≤ opt 0 I) (fun I => opt k I ≤ tau k+e) := by
  sorry

theorem optimal_ratio (ugc : UGC) (noSAT : ¬∃ f : Bits → Bits, polynomial f ∧
    ∀ F : CNF, (sat F ↔ f (codeF F) = [true])) (k : ℕ) :
    sSup {r : ℝ | approximation k r} = tau k := by
  sorry

end RelativeTriplets
