module

public import RootBlob.CoalescentRestriction
public import RootBlob.CoalescentClockDefs

@[expose] public section

namespace RootBlob.Coalescent

theorem choiceSum_cons {α : Type} (score : α → List α → Int)
    (a : α) (xs : List α) :
    choiceSum score (a :: xs) = score a xs +
      choiceSum (fun b rest => score b (a :: rest)) xs := by
  simp [choiceSum, picks, List.map_map, Function.comp_def]

/-- Summing over all chosen positions is independent of their enumeration,
provided the score ignores the order of the unchosen positions. -/
theorem choiceSum_perm {α : Type} (score : α → List α → Int)
    (hscore : ∀ a xs ys, xs.Perm ys → score a xs = score a ys)
    {xs ys : List α} (h : xs.Perm ys) : choiceSum score xs = choiceSum score ys := by
  induction h generalizing score with
  | nil => rfl
  | cons a h ih =>
    rw [choiceSum_cons, choiceSum_cons, hscore a _ _ h]
    congr 1
    apply ih
    intro b xs ys hp
    exact hscore b _ _ (.cons a hp)
  | swap a b rest =>
    simp only [choiceSum_cons]
    have heq : choiceSum (fun c tail => score c (b :: a :: tail)) rest =
        choiceSum (fun c tail => score c (a :: b :: tail)) rest := by
      congr 1
      funext c tail
      exact hscore c _ _ (.swap a b tail)
    rw [heq]
    omega
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ score hscore).trans (ih₂ score hscore)

theorem sum_flatMap_int {α : Type} (xs : List α) (f : α → List Int) :
    (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [ih, List.sum_append]

theorem orderedPairs_sum {α : Type} (score : α × α × List α → Int)
    (xs : List α) :
    ((orderedPairs xs).map score).sum =
      choiceSum (fun a rest => choiceSum (fun b tail => score (a, b, tail)) rest) xs := by
  simp [orderedPairs, List.map_flatMap, sum_flatMap_int, choiceSum,
    List.map_map, Function.comp_def]

theorem orderedPairs_sum_perm {α : Type} (score : α × α × List α → Int)
    (hscore : ∀ a b xs ys, xs.Perm ys → score (a, b, xs) = score (a, b, ys))
    {xs ys : List α} (h : xs.Perm ys) :
    ((orderedPairs xs).map score).sum = ((orderedPairs ys).map score).sum := by
  rw [orderedPairs_sum, orderedPairs_sum]
  apply choiceSum_perm _ _ h
  intro a rest rest' hp
  apply choiceSum_perm _ _ hp
  intro b tail tail' htail
  exact hscore a b tail tail' htail

theorem flatMap_filterMap_option {α β γ : Type} (xs : List α)
    (project : α → Option β) (f : β → List γ) :
    (xs.filterMap project).flatMap f =
      xs.flatMap (fun a => match project a with | none => [] | some b => f b) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases ha : project a <;> simp [ha, ih]

/-- Sample restriction retains exactly the ordered clocks whose two endpoints
remain nonempty, with no change to their multiplicities. -/
theorem project_orderedPairs {α β : Type} (project : α → Option β) (xs : List α) :
    (orderedPairs xs).filterMap (projectPair project) =
      orderedPairs (xs.filterMap project) := by
  have step (p : α × List α) :
      (((picks p.2).map (fun q => (p.1, q.1, q.2))).filterMap
        (projectPair project)) =
      match projectPick project p with
      | none => []
      | some r => (picks r.2).map (fun q => (r.1, q.1, q.2)) := by
    cases ha : project p.1 with
    | none => simp [List.filterMap_map, projectPair, projectPick, ha]
    | some b =>
      simp only [projectPick, ha, Option.map_some]
      rw [← project_picks project p.2, List.map_filterMap, List.filterMap_map]
      apply filterMap_congr_fun
      intro q
      cases hb : project q.1 <;> simp [projectPair, projectPick, ha, hb]
  unfold orderedPairs
  rw [List.filterMap_flatMap]
  simp only [step]
  have hflat := flatMap_filterMap_option (picks xs) (projectPick project)
    (fun r => (picks r.2).map (fun q => (r.1, q.1, q.2)))
  rw [project_picks] at hflat
  refine Eq.trans ?_ hflat.symm
  apply congrArg (fun f => (picks xs).flatMap f)
  funext p
  cases projectPick project p <;> rfl

theorem orderedPairs_perm {α : Type} (xs : List α) (q : α × α × List α)
    (hq : q ∈ orderedPairs xs) : xs.Perm (q.1 :: q.2.1 :: q.2.2) := by
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, hr, hqr⟩ := List.mem_map.mp hq
  cases hqr
  exact (picks_perm xs p hp).trans (.cons p.1 (picks_perm p.2 r hr))

theorem silent_ordered_merge_pruning {α : Type} (keep : α → Bool)
    (forest : List (Tree α)) (q : Tree α × Tree α × List (Tree α))
    (hq : q ∈ orderedPairs forest) (hnone : projectPair (prune keep) q = none) :
    (forestPrune keep (mergePair q)).Perm (forestPrune keep forest) := by
  have hp := (orderedPairs_perm forest q hq).filterMap (prune keep)
  rcases q with ⟨a, b, rest⟩
  cases ha : prune keep a <;> cases hb : prune keep b <;>
    simp [projectPair, ha, hb] at hnone
  all_goals simpa [forestPrune, mergePair, prune, joinPruned, ha, hb] using hp.symm

theorem orderedGenerator_perm {α : Type} (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    {xs ys : List (Tree α)} (h : xs.Perm ys) :
    orderedGenerator test xs = orderedGenerator test ys := by
  unfold orderedGenerator
  rw [hperm xs ys h]
  apply orderedPairs_sum_perm _ _ h
  intro a b rest rest' hp
  change test (.join a b :: rest) - test ys = test (.join a b :: rest') - test ys
  rw [hperm _ _ (.cons (.join a b) hp)]

theorem orderedGenerator_pruning {α : Type} (keep : α → Bool)
    (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (Tree α)) :
    orderedGenerator (fun xs => test (forestPrune keep xs)) forest =
      orderedGenerator test (forestPrune keep forest) := by
  unfold orderedGenerator
  rw [show orderedPairs (forestPrune keep forest) =
      (orderedPairs forest).filterMap (projectPair (prune keep)) from
    (project_orderedPairs (prune keep) forest).symm]
  apply sum_filterMap_zeros
  · intro q hq hnone
    change test (forestPrune keep (mergePair q)) - test (forestPrune keep forest) = 0
    rw [hperm _ _ (silent_ordered_merge_pruning keep forest q hq hnone)]
    exact Int.sub_self _
  · intro q r _ hsome
    change test (forestPrune keep (mergePair q)) - test (forestPrune keep forest) =
      test (mergePair r) - test (forestPrune keep forest)
    rw [active_merge_pruning keep q r hsome]

theorem clockOperator_perm {α : Type} (C : Nat) (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    {xs ys : List (Tree α)} (h : xs.Perm ys) :
    clockOperator C test xs = clockOperator C test ys := by
  simp only [clockOperator, hperm xs ys h, orderedGenerator_perm test hperm h]

theorem clockOperator_pruning {α : Type} (C : Nat) (keep : α → Bool)
    (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (Tree α)) :
    clockOperator C (fun xs => test (forestPrune keep xs)) forest =
      clockOperator C test (forestPrune keep forest) := by
  simp only [clockOperator, orderedGenerator_pruning keep test hperm forest]

theorem clockIterate_perm {α : Type} (C k : Nat) (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys) :
    ∀ xs ys, xs.Perm ys → clockIterate C k test xs = clockIterate C k test ys := by
  induction k with
  | zero => exact hperm
  | succ k ih =>
    intro xs ys hp
    exact clockOperator_perm C (clockIterate C k test) ih hp

/-- Finite-step sampling consistency, derived from the actual merger clocks.
No commutation property of an abstract transition kernel is assumed. -/
theorem clockIterate_pruning {α : Type} (C k : Nat) (keep : α → Bool)
    (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (Tree α)) :
    clockIterate C k (fun xs => test (forestPrune keep xs)) forest =
      clockIterate C k test (forestPrune keep forest) := by
  induction k generalizing forest with
  | zero => rfl
  | succ k ih =>
    simp only [clockIterate]
    have heq : clockIterate C k (fun xs => test (forestPrune keep xs)) =
        (fun xs => clockIterate C k test (forestPrune keep xs)) := funext ih
    rw [heq]
    exact clockOperator_pruning C keep _ (clockIterate_perm C k test hperm) forest

theorem picks_rest_length {α : Type} (xs : List α) (p : α × List α)
    (hp : p ∈ picks xs) : p.2.length = xs.length - 1 := by
  have h := (picks_perm xs p hp).length_eq
  simp only [List.length_cons] at h
  omega

/-- There are exactly `n (n-1)` ordered pair clocks, counting repeated lineage
values separately by their positions. -/
theorem orderedPairs_length {α : Type} (xs : List α) :
    (orderedPairs xs).length = xs.length * (xs.length - 1) := by
  unfold orderedPairs
  rw [List.length_flatMap]
  have heq : (picks xs).map
        (fun p => ((picks p.2).map (fun q => (p.1, q.1, q.2))).length) =
      (picks xs).map (fun _ => xs.length - 1) := by
    apply List.map_congr_left
    intro p hp
    simp [picks_length, picks_rest_length xs p hp]
  rw [heq]
  simp [List.map_const', picks_length]

theorem orderedPairs_length_le {α : Type} (N : Nat) (xs : List α)
    (hN : xs.length ≤ N) : (orderedPairs xs).length ≤ N * (N - 1) := by
  rw [orderedPairs_length]
  exact Nat.mul_le_mul hN (Nat.sub_le_sub_right hN 1)

theorem clockStep_length {α : Type} (N : Nat) (forest : List (Tree α))
    (hN : forest.length ≤ N) :
    (clockStep N forest).length = N * (N - 1) := by
  have h := orderedPairs_length_le N forest hN
  simp only [clockStep, List.length_append, List.length_map, List.length_replicate]
  omega

theorem clockStep_preserves_bound {α : Type} (N : Nat)
    (forest next : List (Tree α)) (hN : forest.length ≤ N)
    (hnext : next ∈ clockStep N forest) : next.length ≤ N := by
  simp only [clockStep, List.mem_append, List.mem_map, List.mem_replicate] at hnext
  rcases hnext with ⟨q, hq, rfl⟩ | ⟨_, rfl⟩
  · have h := (orderedPairs_perm forest q hq).length_eq
    simp only [mergePair, List.length_cons] at h ⊢
    omega
  · exact hN

theorem sum_map_sub_const_int {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    (xs.map (fun a => f a - c)).sum = (xs.map f).sum - (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.cast_ofNat_Int, Int.add_mul, Int.one_mul, ih]
    omega

/-- The operator is precisely the sum over the concrete padded clock list. -/
theorem clockStep_sum {α : Type} (N : Nat) (test : List (Tree α) → Int)
    (forest : List (Tree α)) (hN : forest.length ≤ N) :
    ((clockStep N forest).map test).sum =
      clockOperator (N * (N - 1)) test forest := by
  have h := orderedPairs_length_le N forest hN
  simp only [clockStep, List.map_append, List.map_map, List.sum_append,
    List.map_replicate, List.sum_replicate_int, clockOperator, orderedGenerator]
  rw [sum_map_sub_const_int]
  rw [Int.natCast_sub h, Int.sub_mul]
  simp only [Function.comp_def]
  omega

theorem clockOutcomes_preserves_bound {α : Type} (N k : Nat)
    (forest next : List (Tree α)) (hN : forest.length ≤ N)
    (hnext : next ∈ clockOutcomes N k forest) : next.length ≤ N := by
  induction k generalizing forest with
  | zero =>
    simp only [clockOutcomes, List.mem_singleton] at hnext
    exact hnext ▸ hN
  | succ k ih =>
    obtain ⟨middle, hmiddle, hnext⟩ := List.mem_flatMap.mp hnext
    exact ih middle (clockStep_preserves_bound N forest middle hN hmiddle) hnext

/-- At most `N` active lineages give exactly `[N(N-1)]^k` clock histories.
For `N ≥ 2`, dividing multiplicities by this positive number is a probability law. -/
theorem clockOutcomes_length {α : Type} (N k : Nat) (forest : List (Tree α))
    (hN : forest.length ≤ N) :
    (clockOutcomes N k forest).length = (N * (N - 1)) ^ k := by
  induction k generalizing forest with
  | zero => simp [clockOutcomes]
  | succ k ih =>
    simp only [clockOutcomes, List.length_flatMap]
    have heq : (clockStep N forest).map (fun next => (clockOutcomes N k next).length) =
        (clockStep N forest).map (fun _ => (N * (N - 1)) ^ k) := by
      apply List.map_congr_left
      intro next hnext
      exact ih next (clockStep_preserves_bound N forest next hN hnext)
    rw [heq]
    simp [List.map_const', clockStep_length N forest hN, Nat.pow_succ, Nat.mul_comm]

/-- The recursively enumerated histories give exactly the iterated clock operator. -/
theorem clockOutcomes_sum {α : Type} (N k : Nat) (test : List (Tree α) → Int)
    (forest : List (Tree α)) (hN : forest.length ≤ N) :
    ((clockOutcomes N k forest).map test).sum =
      clockIterate (N * (N - 1)) k test forest := by
  induction k generalizing forest with
  | zero => simp [clockOutcomes, clockIterate]
  | succ k ih =>
    simp only [clockOutcomes, List.map_flatMap, sum_flatMap_int]
    have heq : (clockStep N forest).map (fun next =>
          ((clockOutcomes N k next).map test).sum) =
        (clockStep N forest).map (clockIterate (N * (N - 1)) k test) := by
      apply List.map_congr_left
      intro next hnext
      exact ih next (clockStep_preserves_bound N forest next hN hnext)
    rw [heq, clockStep_sum N _ forest hN]
    rfl

/-- Sampling consistency for the explicit finite law, expressed by every
integer test function that ignores the ordering of active lineages. -/
theorem clockOutcomes_pruning {α : Type} (N k : Nat) (keep : α → Bool)
    (test : List (Tree α) → Int)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (Tree α)) (hN : forest.length ≤ N) :
    ((clockOutcomes N k forest).map (fun xs => test (forestPrune keep xs))).sum =
      ((clockOutcomes N k (forestPrune keep forest)).map test).sum := by
  have hprune : (forestPrune keep forest).length ≤ N :=
    Nat.le_trans (List.length_filterMap_le (prune keep) forest) hN
  rw [clockOutcomes_sum N k _ forest hN, clockIterate_pruning _ _ keep test hperm,
    clockOutcomes_sum N k test _ hprune]

theorem sum_indicator_int {α : Type} (event : α → Bool) (xs : List α) :
    (xs.map (fun x => if event x then (1 : Int) else 0)).sum =
      (xs.countP event : Int) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases ha : event a <;> simp [ha, ih, Int.add_comm]

/-- Every order-invariant event has exactly the same number of clock histories
after pruning as it has in the process started from the pruned sample. Equal
total history counts therefore give equal normalized event probabilities. -/
theorem clockOutcomes_countP_pruning {α : Type} (N k : Nat) (keep : α → Bool)
    (event : List (Tree α) → Bool)
    (hperm : ∀ xs ys, xs.Perm ys → event xs = event ys)
    (forest : List (Tree α)) (hN : forest.length ≤ N) :
    (clockOutcomes N k forest).countP (fun xs => event (forestPrune keep xs)) =
      (clockOutcomes N k (forestPrune keep forest)).countP event := by
  have heq := clockOutcomes_pruning N k keep
    (fun xs => if event xs then (1 : Int) else 0)
    (fun xs ys hp => congrArg (fun b => if b then (1 : Int) else 0) (hperm xs ys hp))
    forest hN
  rw [sum_indicator_int, sum_indicator_int] at heq
  exact Int.ofNat.inj heq

end RootBlob.Coalescent
