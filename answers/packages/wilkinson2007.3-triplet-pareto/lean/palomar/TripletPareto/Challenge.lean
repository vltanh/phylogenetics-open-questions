module

public import TripletPareto.ScoreData
public import TripletPareto.PackData
public import TripletPareto.FiveData

set_option autoImplicit false

@[expose] public section

namespace TripletParetoChallenge
open TripletPareto
open scoped Classical

theorem agreement_profile (t : Tree) : agreement profile t = fitScore t := by
  sorry

theorem weights_correct :
    ((validTriples.map fun q => (q, support q)).filter
      (fun qw => decide (qw.2 ≠ 0))) = weights := by
  sorry

theorem fitScore_eq_score (t : Tree) : fitScore t = score t := by
  sorry

theorem fitScore_le_rawScore (t : Tree) : fitScore t ≤ rawScore t := by
  sorry

theorem split_certificate : ∀ A B : Mask, disjoint A B = true →
    upper A + upper B + crossScore A B ≤ upper (union A B) := by
  sorry

theorem rawScore_le_upper (t : Tree) (ht : Valid t) : rawScore t ≤ upper (leaves t) := by
  sorry

theorem fitScore_le_36 (t : Tree) (ht : Valid t) (hfull : leaves t = 63) :
    fitScore t ≤ 36 := by
  sorry

theorem witness_score : fitScore witness = 36 := by
  sorry

theorem input_scores : ∀ t ∈ profile, fitScore t = 36 := by
  sorry

theorem input_triple_counts :
    (profile.map fun t => (validTriples.filter fun q => decide (Displays t q)).length) =
      [20, 20, 20] := by
  sorry

theorem pareto_counterexample :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    Valid witness ∧ leaves witness = 63 ∧
    (∀ t, Valid t → leaves t = 63 → fitScore t ≤ fitScore witness) ∧
    (∀ t ∈ profile, Displays t (0, 1, 2)) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    ¬ Displays witness (0, 1, 2) ∧ Displays witness (0, 2, 1) := by
  sorry

theorem two_inputs {X : Type} {A B H : Family X}
    (sites : List (Site X)) (d : ∀ q ∈ sites, Distinct q)
    (a : Binary A) (l : Laminar H) :
    pairScore sites A B H ≤ pairScore sites A B A ∧
    (pairScore sites A B A ≤ pairScore sites A B H → ∀ q ∈ sites, Respects A B H q) := by
  sorry

theorem force_cluster {X : Type} {H : Family X}
    (xs : List X) (all : ∀ x, x ∈ xs) (l : Laminar H)
    {C : Cluster X} (p : Proper C) {x : X} (_cx : C x)
    (pairs : ∀ y, C y → x ≠ y → ∀ z, ¬C z → Shows H x y z) : H C := by
  sorry

theorem same_from_triples {X : Type} {H K : Family X}
    (xs : List X) (all : ∀ x, x ∈ xs) (l : Laminar H) (b : Binary K)
    (sub : ∀ x y z, x ≠ y → Shows K x y z → Shows H x y z) : SameShape H K := by
  sorry

theorem six_refinement {X : Type} {H : Family X}
    (l : Laminar H) (a : Taxon → X) :
    ∃ t, Valid t ∧ leaves t = 63 ∧ ∀ q, Restricts H a q → Displays t q := by
  sorry

theorem anchor_certificate : ∀ A B : Mask, disjoint A B = true →
    anchorUpper A + anchorUpper B + anchorCross A B ≤ anchorUpper (union A B) := by
  sorry

theorem adjusted_bound (t : Tree) (ht : Valid t) (u : Triple → Bool)
    (h : ∀ q, u q = true → Displays t q) : adjusted u ≤ anchorUpper (leaves t) := by
  sorry

theorem projected_bounds {X : Type} {H : Family X}
    (l : Laminar H) (a : Taxon → X) :
    gain coreRows (projected H a) + gain pivotRows (projected H a) ≤ 36 ∧
    11 * gain pivotRows (projected H a) + missing (projected H a) ≤ 220 := by
  sorry

theorem grown_binary {t : Tree} (ht : t ∈ examples) (r : Nat) : Binary (grown r t) := by
  sorry

theorem copy_display {r : Nat} {t : Tree}
    (ht : t ∈ examples) (i : Fin r) (q : Triple)
    (d : q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2) :
    Restricts (grown r t) (sectionAt i) q ↔ Displays t q := by
  sorry

theorem extra_display {t : Tree} (ht : t ∈ examples) (r : Nat) :
    ∀ q ∈ extra r, recorded (grown r t) q := by
  sorry

theorem extra_size (r : Nat) : (extra r).length = 5 * pairs r + triples r := by
  sorry

theorem input_properties {r : Nat} (i : Fin r) : ∀ H ∈ growProfile r,
    Binary H ∧ keeps H ∧ ¬opposes H := by
  sorry

theorem profile_distinct {r : Nat} (i : Fin r) : (growProfile r).Nodup := by
  sorry

theorem score_formula {r : Nat} (i : Fin r) (H : Family (Label r)) :
    actualScore i H = liftedScore i H := by
  sorry

theorem listed_nodup {r : Nat} (i : Fin r) : (listed i).Nodup := by
  sorry

theorem supported_list {r : Nat} (i : Fin r) :
    ((allRequests r).filter fun q => decide (occurrences q ≠ 0)).Perm
      ((listed i).filter fun q => decide (occurrences q ≠ 0)) := by
  sorry

theorem fit_formula {r : Nat} (H : Family (Label r)) (i : Fin r) : tripletFit H = actualScore i H := by
  sorry

theorem score_bound {r : Nat} {H : Family (Label r)}
    (l : Laminar H) (i : Fin r) : actualScore i H ≤ optimumValue r := by
  sorry

theorem witness_attains {r : Nat} (i : Fin r) : actualScore i (grown r witness) = optimumValue r := by
  sorry

theorem first_attains {r : Nat} (i : Fin r) :
    actualScore i (grown r inputA) = ceilingWithout r ∧ ¬ opposes (grown r inputA) := by
  sorry

theorem witness_maximizes {r : Nat} (i : Fin r) : Maximizes i (grown r witness) := by
  sorry

theorem exclusion_bound {r : Nat} {H : Family (Label r)}
    (l : Laminar H) (n : ¬ opposes H) (i : Fin r) :
    actualScore i H ≤ ceilingWithout r := by
  sorry

theorem exact_loss {r : Nat} (i : Fin r) :
    ceilingWithout r + (r-1) = optimumValue r ∧
    keeps (grown r inputA) ∧ actualScore i (grown r inputA) = ceilingWithout r ∧
    ∀ K, Laminar K → keeps K → actualScore i K ≤ ceilingWithout r := by
  sorry

theorem robust_reversal {r : Nat} {H : Family (Label r)}
    (l : Laminar H) (i : Fin r)
    (a : optimumValue r < actualScore i H + (r-1)) : opposes H ∧ ¬keeps H := by
  sorry

theorem optimal_pinned {r : Nat} {H : Family (Label r)}
    (h : 2 ≤ r) (i : Fin r) (m : Maximizes i H) : Pinned H := by
  sorry

theorem force_front {r : Nat} {H : Family (Label r)}
    (p : Pinned H) (i : Fin r) : H (front r) := by
  sorry

theorem force_shape {r : Nat} {H : Family (Label r)}
    (p : Pinned H) (i : Fin r)
    (C : Cluster (Label r)) (pr : Proper C) (w : grown r witness C) : H C := by
  sorry

theorem unique_shape {r : Nat} {H : Family (Label r)}
    (h : 2 ≤ r) (i : Fin r) (m : Maximizes i H) :
    SameShape H (grown r witness) := by
  sorry

theorem shared_shape {r : Nat} (h : 2 ≤ r) (i : Fin r) (P : Family (Label r) → Prop)
    (one : ∃ K, P K) (all : ∀ K, P K → Maximizes i K) :
    SameShape (fun C => ∀ K, P K → K C) (grown r witness) := by
  sorry

theorem star_reversal {r : Nat} (h : 2 ≤ r) (i : Fin r) :
    opposes (strictConsensus i) ∧ ¬keeps (strictConsensus i) ∧
    SameShape (strictConsensus i) (grown r witness) := by
  sorry

theorem family_counterexample {r : Nat} (h : 2 ≤ r) (i : Fin r) :
    (growProfile r).Nodup ∧
    (∀ K ∈ growProfile r, Binary K ∧ keeps K ∧ ¬opposes K) ∧
    Binary (grown r witness) ∧ Maximizes i (grown r witness) ∧
    actualScore i (grown r witness) = optimumValue r ∧
    (∀ K, Maximizes i K → SameShape K (grown r witness) ∧ opposes K ∧ ¬keeps K) ∧
    opposes (strictConsensus i) ∧ ¬keeps (strictConsensus i) ∧
    SameShape (strictConsensus i) (grown r witness) := by
  sorry

theorem seven_scores (i : Fin 2) :
    actualScore i (grown 2 witness) = 71 ∧
    actualScore i (grown 2 inputA) = 70 ∧
    (∀ K, Laminar K → ¬opposes K → actualScore i K ≤ 70) ∧
    opposes (strictConsensus i) := by
  sorry

theorem triplet_fit_counterexample (r : Nat) (h : 2 ≤ r) :
    (growProfile r).Nodup ∧
    (∀ K ∈ growProfile r, Binary K ∧ keeps K ∧ ¬opposes K) ∧
    Binary (grown r witness) ∧ FitBest (grown r witness) ∧
    tripletFit (grown r witness) = optimumValue r ∧
    (∀ K : Family (Label r), FitBest K →
      SameShape K (grown r witness) ∧ opposes K ∧ ¬keeps K) ∧
    opposes (tripletStar r) ∧ ¬keeps (tripletStar r) ∧
    SameShape (tripletStar r) (grown r witness) := by
  sorry

theorem sharp_deficit (r : Nat) (h : 1 ≤ r) :
    keeps (grown r inputA) ∧ ¬opposes (grown r inputA) ∧
    tripletFit (grown r inputA) + (r-1) = optimumValue r ∧
    (∀ K : Family (Label r), Laminar K → ¬opposes K →
      tripletFit K ≤ tripletFit (grown r inputA)) := by
  sorry

theorem pattern_mem (t : Tree) (v : Valid t) : patternOf t ∈ patterns (leaves t) := by
  sorry

theorem pattern_realized (M : Mask) (w : Nat) (m : w ∈ patterns M) :
    ∃ t, completeTree M t ∧ patternOf t = w := by
  sorry

theorem dominating_mixture (M : Mask) (m : M ∈ smallMasks) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2)) :
    ∃ L, 0 < mass L ∧ (∀ z ∈ L, z.1 ∈ ballots M) ∧
      ∀ P, (∀ s ∈ P, preserves M s) →
        mass L * profilePoints P (patternOf t) + P.length * margin M (patternOf t) ≤
          blend L (profilePoints P) := by
  sorry

theorem small_dominance (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2)) :
    ∃ u, preserves M u ∧ agreement P t + margin M (patternOf t) ≤ agreement P u := by
  sorry

theorem small_exception (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2))
    (mx : ∀ u, completeTree M u → agreement P u ≤ agreement P t) :
    M = 63 ∧ patternOf t ∈ balancedPatterns ∧
    ∃ u, preserves M u ∧ agreement P t = agreement P u := by
  sorry

theorem optimal_inputs (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2))
    (mx : ∀ u, completeTree M u → agreement P u ≤ agreement P t) :
    ∃ u ∈ P, ∃ v ∈ P, patternOf u ≠ patternOf v ∧
      agreement P u = agreement P t ∧ agreement P v = agreement P t ∧
      2 * P.length ≤ 15 * (P.map patternOf).count (patternOf u) ∧
      2 * P.length ≤ 15 * (P.map patternOf).count (patternOf v) := by
  sorry

theorem balanced_iff (P : List Tree) (p : ∀ s ∈ P, preserves 63 s) :
    let G : List Nat := [1027946624326791681,792773172645596685,576547674928398375,
      1008881110705205283,792773190649921583,54059731405178373]
    (∀ t, completeTree 63 t → agreement P t ≤ agreement P witness) ↔
      (∀ s ∈ P, patternOf s ∈ G) ∧ (∀ y ∈ G, profilePoints P y ≤ agreement P witness) := by
  sorry

theorem unsupported_improves (M : Mask) (m : M ∈ ([7,15] : List Mask)) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, completeTree M s ∧ ¬Displays s (0,1,2))
    (t : Tree) (c : completeTree M t) (e : Displays t (0,1,2)) :
    ∃ u, completeTree M u ∧ ¬Displays u (0,1,2) ∧ agreement P t < agreement P u := by
  sorry

theorem five_checked : ∀ w ∈ patterns 31,
    profilePoints fiveInputs w ≤ 18 ∧
    (profilePoints fiveInputs w = 18 → w = patternOf fiveV) := by
  sorry

theorem five_bound {H : Family (Fin 5)}
    (h : Laminar H) :
    fiveScore H ≤ 18 ∧
    (fiveScore H = 18 → ∀ q ∈ withoutFive, Displays fiveV q →
      (∃ s ∈ fiveInputs, Displays s q) → Restricts H wrap q) := by
  sorry

theorem unsupported_five :
    fiveInputs.Nodup ∧
    (∀ t ∈ fiveInputs, Binary (fiveTree t) ∧ ¬Shows (fiveTree t) 0 1 2 ∧
      (Shows (fiveTree t) 0 2 1 ∨ Shows (fiveTree t) 1 2 0)) ∧
    Binary (fiveTree fiveV) ∧ winsFive (fiveTree fiveV) ∧ fiveScore (fiveTree fiveV) = 18 ∧
    (∀ K, winsFive K → SameShape K (fiveTree fiveV) ∧ Shows K 0 1 2) ∧
    Shows starFive 0 1 2 ∧ SameShape starFive (fiveTree fiveV) := by
  sorry

end TripletParetoChallenge
