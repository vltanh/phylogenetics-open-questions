module

public import MulticopyScoring.Coverage
public import MulticopyScoring.Guides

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
  exact MulticopyScoring.interior_adjacent_occurrences leading middle trailing unique

theorem descendant_signed_coefficient (visits : ℕ) :
    speciesCoefficient visits (visits - 1) = if 0 < visits then 1 else 0 := by
  exact MulticopyScoring.descendant_signed_coefficient visits

theorem descendant_colored_sum {Species : Type*} [DecidableEq Species]
    (all : Finset Species) (color : Species → Fin 3) (i : Fin 3) (visits : Species → ℕ) :
    (∑ s ∈ all.filter (fun s => color s = i), speciesCoefficient (visits s) (visits s - 1)) =
      (ColorCount (all.filter fun s => 0 < visits s) color i : ℤ) := by
  exact MulticopyScoring.descendant_colored_sum all color i visits

theorem correction_count {S : Type*} [DecidableEq S] (s : S) (t : Family S) :
    negative s t = visits s t - 1 := by
  exact MulticopyScoring.correction_count s t

theorem adjacent_count {S : Type*} [DecidableEq S] {Copy : Type*} [DecidableEq Copy]
    (leading middle trailing : List Copy) (unique : (leading ++ middle ++ trailing).Nodup)
    (s : S) (t : Family S) (hm : middle.length = visits s t) :
    ((adjacent (leading ++ middle ++ trailing)).filter
      (fun pair => decide (pair.1 ∈ middle ∧ pair.2 ∈ middle))).length = negative s t := by
  exact MulticopyScoring.adjacent_count leading middle trailing unique s t hm

theorem sparse_events {S : Type*} [DecidableEq S] (t : Family S) : corrections t + (names t).card = tips t := by
  exact MulticopyScoring.sparse_events t

theorem signed_identity {S : Type*} [DecidableEq S] {A : Type*} [AddCommGroup A] (f : S → A) (t : Family S) :
    signedSum f t = ∑ s ∈ names t, f s := by
  exact MulticopyScoring.signed_identity f t

theorem inside_exact {S : Type*} [DecidableEq S] (c : Paint S) (t : Family S) : inside c t = ColorCount (names t) c := by
  exact MulticopyScoring.inside_exact c t

theorem tag_cardinality_test {Species : Type*} [DecidableEq Species]
    (a b : Finset Species) : (a ∪ b).card = a.card + b.card ↔ Disjoint a b := by
  exact MulticopyScoring.tag_cardinality_test a b

theorem valid_iff_checked {S : Type*} [DecidableEq S] (t : Family S) : checkTags t ↔ valid t := by
  exact MulticopyScoring.valid_iff_checked t

theorem exterior_pairwise_disjoint {Species : Type*} [DecidableEq Species]
    (siblings toward : ℕ → Finset Species)
    (speciationCuts : ∀ i, Disjoint (siblings i) (toward i))
    (lowerInside : ∀ i j, i < j → siblings j ⊆ toward i) :
    ∀ i j, i < j → Disjoint (siblings i) (siblings j) := by
  exact MulticopyScoring.exterior_pairwise_disjoint siblings toward speciationCuts lowerInside

theorem exterior_color_pass {Species : Type*} [DecidableEq Species]
    (outside sibling : Finset Species) (color : Species → Fin 3) (i : Fin 3)
    (flag : Bool) (safe : flag = true → Disjoint outside sibling) :
    ColorCount (ExteriorUpdate flag outside sibling) color i =
      ColorCount outside color i + if flag then ColorCount sibling color i else 0 := by
  exact MulticopyScoring.exterior_color_pass outside sibling color i flag safe

theorem exterior_safe {S : Type*} [DecidableEq S] (flag : Bool) (E A B : Finset S) (hE : Disjoint E (A ∪ B))
    (hs : flag = true → Disjoint A B) : Disjoint (ExteriorUpdate flag E B) A := by
  exact MulticopyScoring.exterior_safe flag E A B hE hs

theorem class_distinct {S : Type*} [DecidableEq S] (A B C : Finset S) (c : Paint S)
    (J : Finset MulticopyScoringDraft.Task) (hJ : J ⊆ Assignments)
    (p : MulticopyScoringDraft.Task) (U : Finset S) (b d : S)
    (h : (⟨p,U,b,d⟩ : Σ _ : MulticopyScoringDraft.Task, Finset S × S × S) ∈
      selected A B C c J) : (insert b (insert d U)).card = 4 := by
  exact MulticopyScoring.class_distinct A B C c J hJ p U b d h

theorem local_classes {S : Type*} [DecidableEq S] (A B C : Finset S) (c : Paint S) :
    classes A B C c = LocalWeight (ColorCount A c) (ColorCount B c) (ColorCount C c) := by
  exact MulticopyScoring.local_classes A B C c

theorem unbalanced_weight_equivalence (a b c : ℕ) :
    ((a.choose 2 * b + b.choose 2 * a) * c : ℕ) * 2 =
      a * b * c * (a + b - 2) := by
  exact MulticopyScoring.unbalanced_weight_equivalence a b c

theorem doubled_weight (a b c : Row) :
    LocalWeight a b c * 2 = ∑ p ∈ Assignments,
      ((a p.1).choose 2 * b p.2.1 * b p.2.2 +
       a p.1 * b p.2.1 * c p.2.2 * (a p.1 + b p.2.1 - 2)) := by
  exact MulticopyScoring.doubled_weight a b c

theorem batch_exact {S : Type*} [DecidableEq S] (t : Family S) (ht : valid t) (c : Paint S)
    (E : Finset S) (hE : Disjoint E (names t)) :
    batch c t (ColorCount E c) = explicitScore c t E := by
  exact MulticopyScoring.batch_exact t ht c E hE

theorem forest_exact {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (c : Paint S) : packedWeight forest c = exactWeight forest c := by
  exact MulticopyScoring.forest_exact forest hf c

theorem permute_weight (a b c : Row) (e : Equiv.Perm (Fin 3)) :
    LocalWeight (a ∘ e) (b ∘ e) (c ∘ e) = LocalWeight a b c := by
  exact MulticopyScoring.permute_weight a b c e

theorem permute_forest {S : Type*} [DecidableEq S] (forest : List (Family S))
    (hf : ∀ t ∈ forest, valid t) (c : Paint S) (e : Equiv.Perm (Fin 3)) :
    packedWeight forest (e ∘ c) = packedWeight forest c := by
  exact MulticopyScoring.permute_forest forest hf c e

theorem pruned_names {S : Type*} [DecidableEq S] (t : Family S) (seen : Finset S) :
    members (prune t seen) = names t \ seen := by
  exact MulticopyScoring.pruned_names t seen

theorem pruned_proper {S : Type*} [DecidableEq S] (t : Family S) (seen : Finset S) : proper (prune t seen) := by
  exact MulticopyScoring.pruned_proper t seen

theorem complete_guide {S : Type*} [DecidableEq S] (X : Finset S) (t : Family S) (ht : names t ⊆ X)
    (missing : List S) (hd : missing.Nodup) (h : missing.toFinset = X \ names t) :
    members (guide t missing) = X ∧ proper (guide t missing) := by
  exact MulticopyScoring.complete_guide X t ht missing hd h

theorem guide_transition {S : Type*} [DecidableEq S] (l r : Family S) (h : Disjoint (names l) (names r))
    (missing : List S) :
    displays (names l) (names r) (guide (.node true l r) missing) := by
  exact MulticopyScoring.guide_transition l r h missing

theorem generated_transition {S : Type*} [DecidableEq S] (A B X : Finset S) (t : Family S)
    (ht : valid t) (hx : names t ⊆ X) (hw : witnessed A B t) :
    ∃ g ∈ candidates X t, members g = X ∧ proper g ∧ displays A B g := by
  exact MulticopyScoring.generated_transition A B X t ht hx hw

theorem candidate_count {S : Type*} [DecidableEq S] (X : Finset S) (t : Family S) :
    (candidates X t).length + 1 ≤ tips t := by
  exact MulticopyScoring.candidate_count X t

theorem transfer_optimality {Tree : Type*}
    (allowed : Set Tree) (exactScore batchScore : Tree → ℕ) (best : Tree)
    (same : ∀ tree ∈ allowed, exactScore tree = batchScore tree)
    (batchOptimal : IsOptimal allowed batchScore best) :
    IsOptimal allowed exactScore best := by
  exact MulticopyScoring.transfer_optimality allowed exactScore batchScore best same batchOptimal

theorem optimal_search {A : Type*} (w : A → ℕ) (P : Search A) :
    IsOptimal (choices P) (score w) (optimum w P) := by
  exact MulticopyScoring.optimal_search w P

theorem packed_optimal {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) :
    IsOptimal (choices P) (score (exactWeight forest)) (optimum (packedWeight forest) P) := by
  exact MulticopyScoring.packed_optimal forest hf P

theorem doubled_score {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (tree : Decision (Paint S)) :
    score (twice forest) tree = score (exactWeight forest) tree * 2 := by
  exact MulticopyScoring.doubled_score forest hf tree

theorem native_optimal {S : Type*} [DecidableEq S] (forest : List (Family S)) (hf : ∀ t ∈ forest, valid t)
    (P : Search (Paint S)) :
    let t := optimum (twice forest) P
    IsOptimal (choices P) (score (exactWeight forest)) t ∧
    score (twice forest) t / 2 = score (exactWeight forest) t := by
  exact MulticopyScoring.native_optimal forest hf P

theorem missed_classes {I T : Type*} [DecidableEq I] (pool : Finset I) (accept : T → Finset I)
    (subset : ∀ t, accept t ⊆ pool) (truth best : T)
    (h : (accept truth).card ≤ (accept best).card) :
    (accept truth \ accept best).card ≤ (pool \ accept truth).card := by
  exact MulticopyScoring.missed_classes pool accept subset truth best h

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
  exact MulticopyScoring.recover forest hf P truth ht pool accept subset hs correct gap

theorem seed_success_bound (p failure : ℝ) (k : ℕ)
    (missProbability : failure ≤ (1 - p)^k) :
    1 - (1 - p)^k ≤ 1 - failure := by
  exact MulticopyScoring.seed_success_bound p failure k missProbability

theorem independent_miss {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hn : ∑ w, μ w = 1)
    (test : Ω → Bool) (k : ℕ) :
    (∑ x : Fin k → Ω, ∏ j, if test (x j) then 0 else μ (x j)) =
      (1 - ∑ w, if test w then μ w else 0)^k := by
  exact MulticopyScoring.independent_miss μ hn test k

theorem coverage_bound {Ω I : Type*} [Fintype Ω] (μ : Ω → ℝ) (hm : ∀ w, 0 ≤ μ w)
    (hn : ∑ w, μ w = 1) (tests : Finset I) (observe : I → Ω → Bool) (k : ℕ)
    (success : (Fin k → Ω) → Bool)
    (hc : ∀ x, (∀ i ∈ tests, ∃ j, observe i (x j) = true) → success x = true) :
    1 - (∑ i ∈ tests, (1 - ∑ w, if observe i w then μ w else 0)^k) ≤
      ∑ x : Fin k → Ω, if success x then ∏ j, μ (x j) else 0 := by
  exact MulticopyScoring.coverage_bound μ hm hn tests observe k success hc

end MulticopyScoringDraft
