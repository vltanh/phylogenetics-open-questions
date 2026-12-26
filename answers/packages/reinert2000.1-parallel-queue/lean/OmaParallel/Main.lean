module

public import OmaParallel.Defs

@[expose] public section

open scoped BigOperators

namespace OmaParallelChallenge

private theorem opening_from_neutral (old next : PairMove) :
    openingFlag old next ≤ openingFlag (false, false) next := by
  obtain ⟨oldLeft, oldRight⟩ := old
  obtain ⟨nextLeft, nextRight⟩ := next
  cases oldLeft <;> cases oldRight <;> cases nextLeft <;> cases nextRight <;> decide

private theorem path_from_neutral (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (a b : List ℕ) (old : PairMove) (moves : List PairMove) (nonnegative : 0 ≤ opening) :
    pairPathCost matrix opening a b old moves ≤
      pairPathCost matrix opening a b (false, false) moves := by
  cases moves with
  | nil => simp [pairPathCost]
  | cons next tail =>
    simp only [pairPathCost, pairStep, add_le_add_iff_right, add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left (opening_from_neutral old next) nonnegative

private theorem fold_min_map_mono {A : Type} (items : List A) (f g : A → ℤ)
    (h : ∀ a, f a ≤ g a) (left right : ℤ) (initial : left ≤ right) :
    (items.map f).foldl min left ≤ (items.map g).foldl min right := by
  induction items generalizing left right with
  | nil => exact initial
  | cons a rest ih =>
    exact ih (min left (f a)) (min right (g a)) (min_le_min initial (h a))

theorem empty_pair_step_resets_lane (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (a b : List ℕ) (old : PairMove) (nonnegative : 0 ≤ opening) :
    suffixCost matrix opening a b old ≤ suffixCost matrix opening a b (false, false) := by
  unfold suffixCost
  cases pairPlans (a.length + b.length) a.length b.length with
  | nil => simp [minimumScore]
  | cons moves tail =>
    simp only [List.map_cons, minimumScore]
    exact fold_min_map_mono tail _ _ (fun m => path_from_neutral matrix opening a b old m nonnegative)
      _ _ (path_from_neutral matrix opening a b old moves nonnegative)

theorem lower_bound_vanishes_at_goal {k : ℕ} (p : AlignmentInput k) (x : Prefix k)
    (final : completePrefix p x) : lowerBound p x = 0 := by
  unfold completePrefix at final
  simp [lowerBound, final, suffixCost, pairPlans, pairPathCost, minimumScore]

theorem transition_increases_priority {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (u v : V) (g c : ℤ) (h : (v, c) ∈ G.arcs u) :
    earlier (key G ⟨u, g, none⟩) (key G ⟨v, g + c, some u⟩) := by
  obtain ⟨hr, hf⟩ := ok.2.2.2.2.2 u v c h
  change g + G.heuristic u < g + c + G.heuristic v ∨
    (g + G.heuristic u = g + c + G.heuristic v ∧ G.rank u < G.rank v)
  omega

theorem route_preserves_lower_bound {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (s t : V) (g : ℤ) (path : List V) (h : Route G s t g path) :
    G.heuristic s ≤ g + G.heuristic t := by
  induction h with
  | initial => simp
  | @extend u v g c path _ arc ih =>
    have hstep := (ok.2.2.2.2.2 u v c arc).2
    omega

theorem prefixes_of_bounded_goal_are_admitted {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (s t : V) (initialCost remaining upper : ℤ) (path : List V)
    (route : Route G s t remaining path) (goal : G.rank t = G.targetRank)
    (bound : initialCost + remaining ≤ upper) : initialCost + G.heuristic s ≤ upper := by
  have h := route_preserves_lower_bound G ok s t remaining path route
  rw [ok.2.2.2.2.1 t goal] at h
  omega

theorem generated_candidates_have_later_keys {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (bound : Option ℤ) (e next : Label V)
    (h : next ∈ successors G bound e) : earlier (key G e) (key G next) := by
  unfold successors at h
  obtain ⟨⟨v, c⟩, ha, hc⟩ := List.mem_filterMap.mp h
  simp only at hc
  split at hc
  · cases hc
    exact transition_increases_priority G ok e.state v e.cost c ha
  · simp at hc

private theorem parentIdentity_injective {V : Type} (G : SearchGraph V)
    (h : Function.Injective G.identity) : Function.Injective (parentIdentity G) := by
  intro a b hab
  cases a <;> cases b <;> simp [parentIdentity] at hab ⊢
  exact h hab

private theorem label_eq_of_same_rank {V : Type} (G : SearchGraph V)
    (h : Function.Injective G.identity) (a b : Label V)
    (hs : a.state = b.state) (hc : a.cost = b.cost)
    (hp : parentIdentity G a.parent = parentIdentity G b.parent) : a = b := by
  have hparent := parentIdentity_injective G h hp
  cases a
  cases b
  simp_all

theorem reconciliation_is_associative {V : Type} (G : SearchGraph V) (a b c : Label V) :
    chooseLabel G (chooseLabel G a b) c = chooseLabel G a (chooseLabel G b c) := by
  unfold chooseLabel
  split_ifs <;> first | rfl | omega

theorem reconciliation_is_commutative {V : Type} (G : SearchGraph V)
    (h : Function.Injective G.identity) (a b : Label V) (state : a.state = b.state) :
    chooseLabel G a b = chooseLabel G b a := by
  unfold chooseLabel
  split_ifs with hab hba hba
  · omega
  · rfl
  · rfl
  · exact (label_eq_of_same_rank G h a b state (by omega) (by omega)).symm

end OmaParallelChallenge
