module

public import MulticopyScoring.SearchDefs
public import MulticopyScoring.GuideDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace MulticopyScoringDraft
open Finset

theorem interior_adjacent_occurrences {Copy : Type*} [DecidableEq Copy]
    (leading middle trailing : List Copy) (unique : (leading ++ middle ++ trailing).Nodup) :
    ((adjacent (leading ++ middle ++ trailing)).filter
      (fun pair => decide (pair.1 ∈ middle ∧ pair.2 ∈ middle))).length =
      middle.length - 1 := by
  sorry

theorem descendant_signed_coefficient (visits : ℕ) :
    speciesCoefficient visits (visits - 1) = if 0 < visits then 1 else 0 := by
  sorry

theorem descendant_colored_sum {Species : Type*} [DecidableEq Species]
    (all : Finset Species) (color : Species → Fin 3) (i : Fin 3) (visits : Species → ℕ) :
    (∑ s ∈ all.filter (fun s => color s = i), speciesCoefficient (visits s) (visits s - 1)) =
      (ColorCount (all.filter fun s => 0 < visits s) color i : ℤ) := by
  sorry

theorem correction_count {S : Type*} [DecidableEq S] (s : S) (t : Family S) :
    negative s t = visits s t - 1 := by
  sorry

theorem adjacent_count {S : Type*} [DecidableEq S] {Copy : Type*} [DecidableEq Copy]
    (leading middle trailing : List Copy) (unique : (leading ++ middle ++ trailing).Nodup)
    (s : S) (t : Family S) (hm : middle.length = visits s t) :
    ((adjacent (leading ++ middle ++ trailing)).filter
      (fun pair => decide (pair.1 ∈ middle ∧ pair.2 ∈ middle))).length = negative s t := by
  sorry

theorem sparse_events {S : Type*} [DecidableEq S] (t : Family S) : corrections t + (names t).card = tips t := by
  sorry

theorem signed_identity {S : Type*} [DecidableEq S] {A : Type*} [AddCommGroup A] (f : S → A) (t : Family S) :
    signedSum f t = ∑ s ∈ names t, f s := by
  sorry

theorem inside_exact {S : Type*} [DecidableEq S] (c : Paint S) (t : Family S) : inside c t = ColorCount (names t) c := by
  sorry

theorem tag_cardinality_test {Species : Type*} [DecidableEq Species]
    (a b : Finset Species) : (a ∪ b).card = a.card + b.card ↔ Disjoint a b := by
  sorry

theorem valid_iff_checked {S : Type*} [DecidableEq S] (t : Family S) : checkTags t ↔ valid t := by
  sorry

theorem exterior_pairwise_disjoint {Species : Type*} [DecidableEq Species]
    (siblings toward : ℕ → Finset Species)
    (speciationCuts : ∀ i, Disjoint (siblings i) (toward i))
    (lowerInside : ∀ i j, i < j → siblings j ⊆ toward i) :
    ∀ i j, i < j → Disjoint (siblings i) (siblings j) := by
  sorry

theorem exterior_color_pass {Species : Type*} [DecidableEq Species]
    (outside sibling : Finset Species) (color : Species → Fin 3) (i : Fin 3)
    (flag : Bool) (safe : flag = true → Disjoint outside sibling) :
    ColorCount (ExteriorUpdate flag outside sibling) color i =
      ColorCount outside color i + if flag then ColorCount sibling color i else 0 := by
  sorry

theorem exterior_safe {S : Type*} [DecidableEq S] (flag : Bool) (E A B : Finset S) (hE : Disjoint E (A ∪ B))
    (hs : flag = true → Disjoint A B) : Disjoint (ExteriorUpdate flag E B) A := by
  sorry

theorem class_distinct {S : Type*} [DecidableEq S] (A B C : Finset S) (c : Paint S)
    (J : Finset MulticopyScoringDraft.Task) (hJ : J ⊆ Assignments)
    (p : MulticopyScoringDraft.Task) (U : Finset S) (b d : S)
    (h : (⟨p,U,b,d⟩ : Σ _ : MulticopyScoringDraft.Task, Finset S × S × S) ∈
      selected A B C c J) : (insert b (insert d U)).card = 4 := by
  sorry

theorem local_classes {S : Type*} [DecidableEq S] (A B C : Finset S) (c : Paint S) :
    classes A B C c = LocalWeight (ColorCount A c) (ColorCount B c) (ColorCount C c) := by
  sorry

theorem unbalanced_weight_equivalence (a b c : ℕ) :
    ((a.choose 2 * b + b.choose 2 * a) * c : ℕ) * 2 =
      a * b * c * (a + b - 2) := by
  sorry

theorem doubled_weight (a b c : Row) :
    LocalWeight a b c * 2 = ∑ p ∈ Assignments,
      ((a p.1).choose 2 * b p.2.1 * b p.2.2 +
       a p.1 * b p.2.1 * c p.2.2 * (a p.1 + b p.2.1 - 2)) := by
  sorry

theorem batch_exact {S : Type*} [DecidableEq S] (t : Family S) (ht : valid t) (c : Paint S)
    (E : Finset S) (hE : Disjoint E (names t)) :
    batch c t (ColorCount E c) = explicitScore c t E := by
  sorry

theorem forest_exact {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (c : Paint S) : packedWeight forest c = exactWeight forest c := by
  sorry

theorem permute_weight (a b c : Row) (e : Equiv.Perm (Fin 3)) :
    LocalWeight (a ∘ e) (b ∘ e) (c ∘ e) = LocalWeight a b c := by
  sorry

theorem permute_forest {S : Type*} [DecidableEq S] (forest : List (Family S))
    (hf : ∀ t ∈ forest, valid t) (c : Paint S) (e : Equiv.Perm (Fin 3)) :
    packedWeight forest (e ∘ c) = packedWeight forest c := by
  sorry

theorem pruned_names {S : Type*} [DecidableEq S] (t : Family S) (seen : Finset S) :
    members (prune t seen) = names t \ seen := by
  sorry

theorem pruned_proper {S : Type*} [DecidableEq S] (t : Family S) (seen : Finset S) : proper (prune t seen) := by
  sorry

theorem complete_guide {S : Type*} [DecidableEq S] (X : Finset S) (t : Family S) (ht : names t ⊆ X)
    (missing : List S) (hd : missing.Nodup) (h : missing.toFinset = X \ names t) :
    members (guide t missing) = X ∧ proper (guide t missing) := by
  sorry

theorem guide_transition {S : Type*} [DecidableEq S] (l r : Family S) (h : Disjoint (names l) (names r))
    (missing : List S) :
    displays (names l) (names r) (guide (.node true l r) missing) := by
  sorry

theorem generated_transition {S : Type*} [DecidableEq S] (A B X : Finset S) (t : Family S)
    (ht : valid t) (hx : names t ⊆ X) (hw : witnessed A B t) :
    ∃ g ∈ candidates X t, members g = X ∧ proper g ∧ displays A B g := by
  sorry

theorem candidate_count {S : Type*} [DecidableEq S] (X : Finset S) (t : Family S) :
    (candidates X t).length + 1 ≤ tips t := by
  sorry

theorem transfer_optimality {Tree : Type*}
    (allowed : Set Tree) (exactScore batchScore : Tree → ℕ) (best : Tree)
    (same : ∀ tree ∈ allowed, exactScore tree = batchScore tree)
    (batchOptimal : IsOptimal allowed batchScore best) :
    IsOptimal allowed exactScore best := by
  sorry

theorem optimal_search {A : Type*} (w : A → ℕ) (P : Search A) :
    IsOptimal (choices P) (score w) (optimum w P) := by
  sorry

theorem packed_optimal {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) :
    IsOptimal (choices P) (score (exactWeight forest)) (optimum (packedWeight forest) P) := by
  sorry

theorem doubled_score {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (tree : Decision (Paint S)) :
    score (twice forest) tree = score (exactWeight forest) tree * 2 := by
  sorry

theorem native_optimal {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) :
    let t := optimum (twice forest) P
    IsOptimal (choices P) (score (exactWeight forest)) t ∧
    score (twice forest) t / 2 = score (exactWeight forest) t := by
  sorry

theorem missed_classes {I T : Type*} [DecidableEq I] (pool : Finset I) (accept : T → Finset I)
    (subset : ∀ t, accept t ⊆ pool) (truth best : T)
    (h : (accept truth).card ≤ (accept best).card) :
    (accept truth \ accept best).card ≤ (pool \ accept truth).card := by
  sorry

theorem recover {S I : Type*} [DecidableEq S] [DecidableEq I]
    (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) (truth : Decision (Paint S)) (ht : truth ∈ choices P)
    (pool : Finset I) (accept : Decision (Paint S) → Finset I)
    (subset : ∀ t, accept t ⊆ pool)
    (hs : ∀ t ∈ choices P, score (exactWeight forest) t = (accept t).card)
    (correct : Decision (Paint S) → Prop)
    (gap : ∀ t ∈ choices P, ¬ correct t →
      (pool \ accept truth).card < (accept truth \ accept t).card) :
    correct (optimum (twice forest) P) := by
  sorry

theorem seed_success_bound (p failure : ℝ) (k : ℕ)
    (missProbability : failure ≤ (1 - p)^k) :
    1 - (1 - p)^k ≤ 1 - failure := by
  sorry

theorem independent_miss {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hn : ∑ w, μ w = 1)
    (test : Ω → Bool) (k : ℕ) :
    (∑ x : Fin k → Ω, ∏ j, if test (x j) then 0 else μ (x j)) =
      (1 - ∑ w, if test w then μ w else 0)^k := by
  sorry

theorem coverage_bound {Ω I : Type*} [Fintype Ω] (μ : Ω → ℝ) (hm : ∀ w, 0 ≤ μ w)
    (hn : ∑ w, μ w = 1) (tests : Finset I) (observe : I → Ω → Bool) (k : ℕ)
    (success : (Fin k → Ω) → Bool)
    (hc : ∀ x, (∀ i ∈ tests, ∃ j, observe i (x j) = true) → success x = true) :
    1 - (∑ i ∈ tests, (1 - ∑ w, if observe i w then μ w else 0)^k) ≤
      ∑ x : Fin k → Ω, if success x then ∏ j, μ (x j) else 0 := by
  sorry

end MulticopyScoringDraft
