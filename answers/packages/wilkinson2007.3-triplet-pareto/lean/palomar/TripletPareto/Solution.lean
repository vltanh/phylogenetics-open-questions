module

public import TripletPareto

set_option autoImplicit false

@[expose] public section

namespace TripletParetoChallenge
open TripletPareto
open scoped Classical

theorem agreement_profile (t : Tree) : agreement profile t = fitScore t := by
  exact TripletPareto.agreement_profile t

theorem weights_correct :
    ((validTriples.map fun q => (q, support q)).filter
      (fun qw => decide (qw.2 ≠ 0))) = weights := by
  exact TripletPareto.weights_correct

theorem fitScore_eq_score (t : Tree) : fitScore t = score t := by
  exact TripletPareto.fitScore_eq_score t

theorem fitScore_le_rawScore (t : Tree) : fitScore t ≤ rawScore t := by
  exact TripletPareto.fitScore_le_rawScore t

theorem split_certificate : ∀ A B : Mask, disjoint A B = true →
    upper A + upper B + crossScore A B ≤ upper (union A B) := by
  exact TripletPareto.split_certificate

theorem rawScore_le_upper (t : Tree) (ht : Valid t) : rawScore t ≤ upper (leaves t) := by
  exact TripletPareto.rawScore_le_upper t ht

theorem fitScore_le_36 (t : Tree) (ht : Valid t) (hfull : leaves t = 63) :
    fitScore t ≤ 36 := by
  exact TripletPareto.fitScore_le_36 t ht hfull

theorem witness_score : fitScore witness = 36 := by
  exact TripletPareto.witness_score

theorem input_scores : ∀ t ∈ profile, fitScore t = 36 := by
  exact TripletPareto.input_scores

theorem input_triple_counts :
    (profile.map fun t => (validTriples.filter fun q => decide (Displays t q)).length) =
      [20, 20, 20] := by
  exact TripletPareto.input_triple_counts

theorem pareto_counterexample :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    Valid witness ∧ leaves witness = 63 ∧
    (∀ t, Valid t → leaves t = 63 → fitScore t ≤ fitScore witness) ∧
    (∀ t ∈ profile, Displays t (0, 1, 2)) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    ¬ Displays witness (0, 1, 2) ∧ Displays witness (0, 2, 1) := by
  exact TripletPareto.pareto_counterexample

theorem two_inputs {X : Type} {A B H : Family X}
    (sites : List (Site X)) (d : ∀ q ∈ sites, Distinct q)
    (a : Binary A) (l : Laminar H) :
    pairScore sites A B H ≤ pairScore sites A B A ∧
    (pairScore sites A B A ≤ pairScore sites A B H → ∀ q ∈ sites, Respects A B H q) := by
  exact TripletPareto.two_inputs sites d a l

theorem force_cluster {X : Type} {H : Family X}
    (xs : List X) (all : ∀ x, x ∈ xs) (l : Laminar H)
    {C : Cluster X} (p : Proper C) {x : X} (_cx : C x)
    (pairs : ∀ y, C y → x ≠ y → ∀ z, ¬C z → Shows H x y z) : H C := by
  exact TripletPareto.force_cluster xs all l p _cx pairs

theorem same_from_triples {X : Type} {H K : Family X}
    (xs : List X) (all : ∀ x, x ∈ xs) (l : Laminar H) (b : Binary K)
    (sub : ∀ x y z, x ≠ y → Shows K x y z → Shows H x y z) : SameShape H K := by
  exact TripletPareto.same_from_triples xs all l b sub

theorem six_refinement {X : Type} {H : Family X}
    (l : Laminar H) (a : Taxon → X) :
    ∃ t, Valid t ∧ leaves t = 63 ∧ ∀ q, Restricts H a q → Displays t q := by
  exact TripletPareto.six_refinement l a

theorem anchor_certificate : ∀ A B : Mask, disjoint A B = true →
    anchorUpper A + anchorUpper B + anchorCross A B ≤ anchorUpper (union A B) := by
  exact TripletPareto.anchor_certificate

theorem adjusted_bound (t : Tree) (ht : Valid t) (u : Triple → Bool)
    (h : ∀ q, u q = true → Displays t q) : adjusted u ≤ anchorUpper (leaves t) := by
  exact TripletPareto.adjusted_bound t ht u h

theorem projected_bounds {X : Type} {H : Family X}
    (l : Laminar H) (a : Taxon → X) :
    gain coreRows (projected H a) + gain pivotRows (projected H a) ≤ 36 ∧
    11 * gain pivotRows (projected H a) + missing (projected H a) ≤ 220 := by
  exact TripletPareto.projected_bounds l a

theorem grown_binary {t : Tree} (ht : t ∈ examples) (r : Nat) : Binary (grown r t) := by
  exact TripletPareto.grown_binary ht r

theorem copy_display {r : Nat} {t : Tree}
    (ht : t ∈ examples) (i : Fin r) (q : Triple)
    (d : q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2) :
    Restricts (grown r t) (sectionAt i) q ↔ Displays t q := by
  exact TripletPareto.copy_display ht i q d

theorem extra_display {t : Tree} (ht : t ∈ examples) (r : Nat) :
    ∀ q ∈ extra r, recorded (grown r t) q := by
  exact TripletPareto.extra_display ht r

theorem extra_size (r : Nat) : (extra r).length = 5 * pairs r + triples r := by
  exact TripletPareto.extra_size r

theorem input_properties {r : Nat} (i : Fin r) : ∀ H ∈ growProfile r,
    Binary H ∧ keeps H ∧ ¬opposes H := by
  exact TripletPareto.input_properties i

theorem profile_distinct {r : Nat} (i : Fin r) : (growProfile r).Nodup := by
  exact TripletPareto.profile_distinct i

theorem score_formula {r : Nat} (i : Fin r) (H : Family (Label r)) :
    actualScore i H = liftedScore i H := by
  exact TripletPareto.score_formula i H

theorem listed_nodup {r : Nat} (i : Fin r) : (listed i).Nodup := by
  exact TripletPareto.listed_nodup i

theorem supported_list {r : Nat} (i : Fin r) :
    ((allRequests r).filter fun q => decide (occurrences q ≠ 0)).Perm
      ((listed i).filter fun q => decide (occurrences q ≠ 0)) := by
  exact TripletPareto.supported_list i

theorem fit_formula {r : Nat} (H : Family (Label r)) (i : Fin r) : tripletFit H = actualScore i H := by
  exact TripletPareto.fit_formula H i

theorem score_bound {r : Nat} {H : Family (Label r)}
    (l : Laminar H) (i : Fin r) : actualScore i H ≤ optimumValue r := by
  exact TripletPareto.score_bound l i

theorem witness_attains {r : Nat} (i : Fin r) : actualScore i (grown r witness) = optimumValue r := by
  exact TripletPareto.witness_attains i

theorem first_attains {r : Nat} (i : Fin r) :
    actualScore i (grown r inputA) = ceilingWithout r ∧ ¬ opposes (grown r inputA) := by
  exact TripletPareto.first_attains i

theorem witness_maximizes {r : Nat} (i : Fin r) : Maximizes i (grown r witness) := by
  exact TripletPareto.witness_maximizes i

theorem exclusion_bound {r : Nat} {H : Family (Label r)}
    (l : Laminar H) (n : ¬ opposes H) (i : Fin r) :
    actualScore i H ≤ ceilingWithout r := by
  exact TripletPareto.exclusion_bound l n i

theorem exact_loss {r : Nat} (i : Fin r) :
    ceilingWithout r + (r-1) = optimumValue r ∧
    keeps (grown r inputA) ∧ actualScore i (grown r inputA) = ceilingWithout r ∧
    ∀ K, Laminar K → keeps K → actualScore i K ≤ ceilingWithout r := by
  exact TripletPareto.exact_loss i

theorem robust_reversal {r : Nat} {H : Family (Label r)}
    (l : Laminar H) (i : Fin r)
    (a : optimumValue r < actualScore i H + (r-1)) : opposes H ∧ ¬keeps H := by
  exact TripletPareto.robust_reversal l i a

theorem optimal_pinned {r : Nat} {H : Family (Label r)}
    (h : 2 ≤ r) (i : Fin r) (m : Maximizes i H) : Pinned H := by
  exact TripletPareto.optimal_pinned h i m

theorem force_front {r : Nat} {H : Family (Label r)}
    (p : Pinned H) (i : Fin r) : H (front r) := by
  exact TripletPareto.force_front p i

theorem force_shape {r : Nat} {H : Family (Label r)}
    (p : Pinned H) (i : Fin r)
    (C : Cluster (Label r)) (pr : Proper C) (w : grown r witness C) : H C := by
  exact TripletPareto.force_shape p i C pr w

theorem unique_shape {r : Nat} {H : Family (Label r)}
    (h : 2 ≤ r) (i : Fin r) (m : Maximizes i H) :
    SameShape H (grown r witness) := by
  exact TripletPareto.unique_shape h i m

theorem shared_shape {r : Nat} (h : 2 ≤ r) (i : Fin r) (P : Family (Label r) → Prop)
    (one : ∃ K, P K) (all : ∀ K, P K → Maximizes i K) :
    SameShape (fun C => ∀ K, P K → K C) (grown r witness) := by
  exact TripletPareto.shared_shape h i P one all

theorem star_reversal {r : Nat} (h : 2 ≤ r) (i : Fin r) :
    opposes (strictConsensus i) ∧ ¬keeps (strictConsensus i) ∧
    SameShape (strictConsensus i) (grown r witness) := by
  exact TripletPareto.star_reversal h i

theorem family_counterexample {r : Nat} (h : 2 ≤ r) (i : Fin r) :
    (growProfile r).Nodup ∧
    (∀ K ∈ growProfile r, Binary K ∧ keeps K ∧ ¬opposes K) ∧
    Binary (grown r witness) ∧ Maximizes i (grown r witness) ∧
    actualScore i (grown r witness) = optimumValue r ∧
    (∀ K, Maximizes i K → SameShape K (grown r witness) ∧ opposes K ∧ ¬keeps K) ∧
    opposes (strictConsensus i) ∧ ¬keeps (strictConsensus i) ∧
    SameShape (strictConsensus i) (grown r witness) := by
  exact TripletPareto.family_counterexample h i

theorem seven_scores (i : Fin 2) :
    actualScore i (grown 2 witness) = 71 ∧
    actualScore i (grown 2 inputA) = 70 ∧
    (∀ K, Laminar K → ¬opposes K → actualScore i K ≤ 70) ∧
    opposes (strictConsensus i) := by
  exact TripletPareto.seven_scores i

theorem triplet_fit_counterexample (r : Nat) (h : 2 ≤ r) :
    (growProfile r).Nodup ∧
    (∀ K ∈ growProfile r, Binary K ∧ keeps K ∧ ¬opposes K) ∧
    Binary (grown r witness) ∧ FitBest (grown r witness) ∧
    tripletFit (grown r witness) = optimumValue r ∧
    (∀ K : Family (Label r), FitBest K →
      SameShape K (grown r witness) ∧ opposes K ∧ ¬keeps K) ∧
    opposes (tripletStar r) ∧ ¬keeps (tripletStar r) ∧
    SameShape (tripletStar r) (grown r witness) := by
  exact TripletPareto.triplet_fit_counterexample r h

theorem sharp_deficit (r : Nat) (h : 1 ≤ r) :
    keeps (grown r inputA) ∧ ¬opposes (grown r inputA) ∧
    tripletFit (grown r inputA) + (r-1) = optimumValue r ∧
    (∀ K : Family (Label r), Laminar K → ¬opposes K →
      tripletFit K ≤ tripletFit (grown r inputA)) := by
  exact TripletPareto.sharp_deficit r h

theorem pattern_mem (t : Tree) (v : Valid t) : patternOf t ∈ patterns (leaves t) := by
  exact TripletPareto.pattern_mem t v

theorem pattern_realized (M : Mask) (w : Nat) (m : w ∈ patterns M) :
    ∃ t, completeTree M t ∧ patternOf t = w := by
  exact TripletPareto.pattern_realized M w m

theorem dominating_mixture (M : Mask) (m : M ∈ smallMasks) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2)) :
    ∃ L, 0 < mass L ∧ (∀ z ∈ L, z.1 ∈ ballots M) ∧
      ∀ P, (∀ s ∈ P, preserves M s) →
        mass L * profilePoints P (patternOf t) + P.length * margin M (patternOf t) ≤
          blend L (profilePoints P) := by
  exact TripletPareto.dominating_mixture M m t c e

theorem small_dominance (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2)) :
    ∃ u, preserves M u ∧ agreement P t + margin M (patternOf t) ≤ agreement P u := by
  exact TripletPareto.small_dominance M m P ne p t c e

theorem small_exception (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2))
    (mx : ∀ u, completeTree M u → agreement P u ≤ agreement P t) :
    M = 63 ∧ patternOf t ∈ balancedPatterns ∧
    ∃ u, preserves M u ∧ agreement P t = agreement P u := by
  exact TripletPareto.small_exception M m P ne p t c e mx

theorem optimal_inputs (M : Mask) (m : M ∈ smallMasks) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, preserves M s) (t : Tree)
    (c : completeTree M t) (e : ¬Displays t (0,1,2))
    (mx : ∀ u, completeTree M u → agreement P u ≤ agreement P t) :
    ∃ u ∈ P, ∃ v ∈ P, patternOf u ≠ patternOf v ∧
      agreement P u = agreement P t ∧ agreement P v = agreement P t ∧
      2 * P.length ≤ 15 * (P.map patternOf).count (patternOf u) ∧
      2 * P.length ≤ 15 * (P.map patternOf).count (patternOf v) := by
  exact TripletPareto.optimal_inputs M m P ne p t c e mx

theorem balanced_iff (P : List Tree) (p : ∀ s ∈ P, preserves 63 s) :
    let G : List Nat := [1027946624326791681,792773172645596685,576547674928398375,
      1008881110705205283,792773190649921583,54059731405178373]
    (∀ t, completeTree 63 t → agreement P t ≤ agreement P witness) ↔
      (∀ s ∈ P, patternOf s ∈ G) ∧ (∀ y ∈ G, profilePoints P y ≤ agreement P witness) := by
  exact TripletPareto.balanced_iff P p

theorem unsupported_improves (M : Mask) (m : M ∈ ([7,15] : List Mask)) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, completeTree M s ∧ ¬Displays s (0,1,2))
    (t : Tree) (c : completeTree M t) (e : Displays t (0,1,2)) :
    ∃ u, completeTree M u ∧ ¬Displays u (0,1,2) ∧ agreement P t < agreement P u := by
  exact TripletPareto.unsupported_improves M m P ne p t c e

theorem five_checked : ∀ w ∈ patterns 31,
    profilePoints fiveInputs w ≤ 18 ∧
    (profilePoints fiveInputs w = 18 → w = patternOf fiveV) := by
  exact TripletPareto.five_checked

theorem five_bound {H : Family (Fin 5)}
    (h : Laminar H) :
    fiveScore H ≤ 18 ∧
    (fiveScore H = 18 → ∀ q ∈ withoutFive, Displays fiveV q →
      (∃ s ∈ fiveInputs, Displays s q) → Restricts H wrap q) := by
  exact TripletPareto.five_bound h

theorem unsupported_five :
    fiveInputs.Nodup ∧
    (∀ t ∈ fiveInputs, Binary (fiveTree t) ∧ ¬Shows (fiveTree t) 0 1 2 ∧
      (Shows (fiveTree t) 0 2 1 ∨ Shows (fiveTree t) 1 2 0)) ∧
    Binary (fiveTree fiveV) ∧ winsFive (fiveTree fiveV) ∧ fiveScore (fiveTree fiveV) = 18 ∧
    (∀ K, winsFive K → SameShape K (fiveTree fiveV) ∧ Shows K 0 1 2) ∧
    Shows starFive 0 1 2 ∧ SameShape starFive (fiveTree fiveV) := by
  exact TripletPareto.unsupported_five

end TripletParetoChallenge
