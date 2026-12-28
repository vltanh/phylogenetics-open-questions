module

public import RootBlob.CoalescentDefs

@[expose] public section

namespace RootBlob.Coalescent

theorem filterMap_congr_fun {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a, f a = g a) : xs.filterMap f = xs.filterMap g :=
  congrArg (fun k => xs.filterMap k) (funext h)

theorem prune_join {α : Type} (keep : α → Bool) (left right : Tree α) :
    prune keep (.join left right) = joinPruned (prune keep left) (prune keep right) := rfl

theorem prune_idempotent {α : Type} (keep : α → Bool) (tree : Tree α) :
    (prune keep tree).bind (prune keep) = prune keep tree := by
  induction tree with
  | leaf a => cases ha : keep a <;> simp [prune, ha]
  | join left right ihl ihr =>
    cases hl : prune keep left <;> cases hr : prune keep right <;>
      simp_all [prune, joinPruned]

theorem forestPrune_idempotent {α : Type} (keep : α → Bool) (forest : List (Tree α)) :
    forestPrune keep (forestPrune keep forest) = forestPrune keep forest := by
  unfold forestPrune
  rw [List.filterMap_filterMap]
  apply filterMap_congr_fun
  exact prune_idempotent keep

theorem picks_length {α : Type} (xs : List α) : (picks xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [picks, ih]

/-- The concrete clock list contains exactly one clock per unordered pair of positions. -/
theorem pairPicks_length {α : Type} (xs : List α) :
    2 * (pairPicks xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [pairPicks, List.length_append, List.length_map, picks_length,
      List.length_cons, Nat.add_sub_cancel]
    cases hn : rest.length with
    | zero => simp_all
    | succ n =>
      simp only [hn, Nat.succ_sub_one, Nat.add_mul,
        Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
      omega

theorem project_picks {α β : Type} (project : α → Option β) (xs : List α) :
    (picks xs).filterMap (projectPick project) = picks (xs.filterMap project) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases ha : project a with
    | none =>
      simp only [picks, List.filterMap_cons, projectPick, ha, Option.map_none]
      rw [List.filterMap_map]
      apply Eq.trans (b := (picks rest).filterMap (projectPick project))
      · apply filterMap_congr_fun
        intro q
        simp [projectPick, ha]
      · exact ih
    | some b =>
      simp only [picks, List.filterMap_cons, projectPick, ha, Option.map_some]
      congr 1
      rw [← ih, List.map_filterMap, List.filterMap_map]
      apply filterMap_congr_fun
      intro q
      cases hq' : project q.1 <;>
        simp [projectPick, hq', ha]

theorem project_pairPicks {α β : Type} (project : α → Option β) (xs : List α) :
    (pairPicks xs).filterMap (projectPair project) = pairPicks (xs.filterMap project) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases ha : project a with
    | none =>
      simp only [pairPicks, List.filterMap_append, List.filterMap_map,
        List.filterMap_cons, ha]
      have hfirst : List.filterMap (projectPair project ∘ fun q => (a, q.1, q.2))
          (picks rest) = [] := by
        simp [projectPair, ha]
      rw [hfirst, List.nil_append]
      apply Eq.trans (b := (pairPicks rest).filterMap (projectPair project))
      · apply filterMap_congr_fun
        intro q
        simp [projectPair, ha]
      · exact ih
    | some b =>
      simp only [pairPicks, List.filterMap_append, List.filterMap_map,
        List.filterMap_cons, ha]
      rw [← project_picks project rest, ← ih, List.map_filterMap, List.map_filterMap]
      congr 1
      · apply filterMap_congr_fun
        intro q
        cases hq' : project q.1 <;>
          simp [projectPair, projectPick, hq', ha]
      · apply filterMap_congr_fun
        intro q
        cases hq' : project q.1 <;> cases hq'' : project q.2.1 <;>
          simp [projectPair, hq', hq'', ha]

/-- Restricting a forest deletes precisely the pair clocks with an empty endpoint.
The equality retains multiplicities and the complete surviving genealogies. -/
theorem retained_pair_clocks {α : Type} (keep : α → Bool) (forest : List (Tree α)) :
    (pairPicks forest).filterMap (projectPair (prune keep)) =
      pairPicks (forestPrune keep forest) :=
  project_pairPicks (prune keep) forest

theorem picks_perm {α : Type} (xs : List α) (q : α × List α)
    (hq : q ∈ picks xs) : xs.Perm (q.1 :: q.2) := by
  induction xs generalizing q with
  | nil => simp [picks] at hq
  | cons a rest ih =>
    simp only [picks, List.mem_cons, List.mem_map] at hq
    rcases hq with hq | ⟨r, hr, hq⟩
    · cases hq
      exact .refl _
    · cases hq
      exact (List.Perm.cons a (ih r hr)).trans (List.Perm.swap r.1 a r.2)

theorem pairPicks_perm {α : Type} (xs : List α) (q : α × α × List α)
    (hq : q ∈ pairPicks xs) : xs.Perm (q.1 :: q.2.1 :: q.2.2) := by
  induction xs generalizing q with
  | nil => simp [pairPicks] at hq
  | cons a rest ih =>
    simp only [pairPicks, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩
    · cases hq
      exact List.Perm.cons a (picks_perm rest r hr)
    · cases hq
      exact (List.Perm.cons a (ih r hr)).trans
        ((List.Perm.swap r.1 a (r.2.1 :: r.2.2)).trans
          (List.Perm.cons r.1 (List.Perm.swap r.2.1 a r.2.2)))

/-- A surviving pair event records exactly the pruned merged genealogy. -/
theorem active_merge_pruning {α : Type} (keep : α → Bool)
    (q r : Tree α × Tree α × List (Tree α))
    (h : projectPair (prune keep) q = some r) :
    forestPrune keep (mergePair q) = mergePair r := by
  rcases q with ⟨a, b, rest⟩
  cases ha : prune keep a <;> cases hb : prune keep b <;>
    simp [projectPair, ha, hb] at h
  cases h
  simp [forestPrune, mergePair, prune, joinPruned, ha, hb]

/-- A pair with at most one retained lineage has no observable genealogical effect.
Only the arbitrary ordering of the active forest can change. -/
theorem silent_merge_pruning {α : Type} (keep : α → Bool)
    (forest : List (Tree α)) (q : Tree α × Tree α × List (Tree α))
    (hq : q ∈ pairPicks forest) (hnone : projectPair (prune keep) q = none) :
    (forestPrune keep (mergePair q)).Perm (forestPrune keep forest) := by
  have hp := (pairPicks_perm forest q hq).filterMap (prune keep)
  rcases q with ⟨a, b, rest⟩
  cases ha : prune keep a <;> cases hb : prune keep b <;>
    simp [projectPair, ha, hb] at hnone
  all_goals simpa [forestPrune, mergePair, prune, joinPruned, ha, hb] using hp.symm

theorem sum_filterMap_zeros {α β : Type} (xs : List α) (project : α → Option β)
    (f : α → Int) (g : β → Int)
    (hzero : ∀ a, a ∈ xs → project a = none → f a = 0)
    (hvalue : ∀ a b, a ∈ xs → project a = some b → f a = g b) :
    (xs.map f).sum = ((xs.filterMap project).map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hr := ih
      (fun b hb h => hzero b (List.mem_cons_of_mem a hb) h)
      (fun b c hb h => hvalue b c (List.mem_cons_of_mem a hb) h)
    cases ha : project a with
    | none => simp [ha, hzero a (by simp) ha, hr]
    | some b => simp [ha, hvalue a b (by simp) ha, hr]

/-- Concrete Kingman generator consistency for complete genealogical forests.
Deleting unsampled labels preserves each retained pair's unit-rate clock;
the other clocks contribute zero to every order-invariant integer test function. -/
theorem kingman_generator_pruning {α : Type} (keep : α → Bool)
    (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (Tree α)) :
    generator (fun xs => test (forestPrune keep xs)) forest =
      generator test (forestPrune keep forest) := by
  unfold generator
  rw [← retained_pair_clocks keep forest]
  apply sum_filterMap_zeros
  · intro q hq hnone
    change test (forestPrune keep (mergePair q)) - test (forestPrune keep forest) = 0
    rw [hperm _ _ (silent_merge_pruning keep forest q hq hnone)]
    exact Int.sub_self _
  · intro q r _ hsome
    change test (forestPrune keep (mergePair q)) - test (forestPrune keep forest) =
      test (mergePair r) - test (forestPrune keep forest)
    rw [active_merge_pruning keep q r hsome]

end RootBlob.Coalescent
