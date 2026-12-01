module

public import RootBlob.RoutingDefs
public import RootBlob.CoalescentRestriction
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace RootBlob.Coalescent

open scoped BigOperators

theorem routingMean_const {P α : Type} [Fintype P] (p : ProbabilityVector P)
    (forest : List (Tree α)) (c : ℝ) : routingMean p forest (fun _ => c) = c := by
  induction forest with
  | nil => rfl
  | cons tree rest ih =>
    simp only [routingMean, ih]
    rw [← Finset.sum_mul, p.mass, one_mul]

theorem routingMean_nonneg {P α : Type} [Fintype P] (p : ProbabilityVector P)
    (forest : List (Tree α)) (test : List (P × Tree α) → ℝ)
    (htest : ∀ routed, 0 ≤ test routed) : 0 ≤ routingMean p forest test := by
  induction forest generalizing test with
  | nil => exact htest []
  | cons tree rest ih =>
    apply Finset.sum_nonneg
    intro parent _
    exact mul_nonneg (p.nonneg parent) (ih _ (fun routed => htest ((parent, tree) :: routed)))

/-- Integrating out the parental choices of deleted lineages leaves exactly the
conditional-independent routing law of the retained ancestral genealogies. -/
theorem routingMean_pruning {P α : Type} [Fintype P] (p : ProbabilityVector P)
    (keep : α → Bool) (forest : List (Tree α)) (test : List (P × Tree α) → ℝ) :
    routingMean p forest (fun routed => test (pruneRouting keep routed)) =
      routingMean p (forestPrune keep forest) test := by
  induction forest generalizing test with
  | nil => rfl
  | cons tree rest ih =>
    cases ht : prune keep tree with
    | none =>
      simp only [routingMean, forestPrune, List.filterMap_cons, ht]
      calc
        (∑ parent, p.weight parent * routingMean p rest
            (fun routed => test (pruneRouting keep ((parent, tree) :: routed)))) =
            ∑ parent, p.weight parent * routingMean p (forestPrune keep rest) test := by
          apply Finset.sum_congr rfl
          intro parent _
          congr 1
          calc
            routingMean p rest
                (fun routed => test (pruneRouting keep ((parent, tree) :: routed))) =
                routingMean p rest (fun routed => test (pruneRouting keep routed)) := by
              apply congrArg (routingMean p rest)
              funext routed
              simp [pruneRouting, projectRouting, ht]
            _ = _ := ih test
        _ = _ := by
          rw [← Finset.sum_mul, p.mass, one_mul]
          rfl
    | some retained =>
      simp only [routingMean, forestPrune, List.filterMap_cons, ht]
      apply Finset.sum_congr rfl
      intro parent _
      congr 1
      calc
        routingMean p rest
            (fun routed => test (pruneRouting keep ((parent, tree) :: routed))) =
            routingMean p rest
              (fun routed => test ((parent, retained) :: pruneRouting keep routed)) := by
          apply congrArg (routingMean p rest)
          funext routed
          simp [pruneRouting, projectRouting, ht]
        _ = _ := ih (fun routed => test ((parent, retained) :: routed))

/-- A shared latent probability vector may correlate all parental choices.
Finite mixing preserves the exact sample-restriction identity. -/
theorem mixtureRoutingMean_pruning {H P α : Type} [Fintype H] [Fintype P]
    (latent : ProbabilityVector H) (parent : H → ProbabilityVector P)
    (keep : α → Bool) (forest : List (Tree α)) (test : List (P × Tree α) → ℝ) :
    mixtureRoutingMean latent parent forest (fun routed => test (pruneRouting keep routed)) =
      mixtureRoutingMean latent parent (forestPrune keep forest) test := by
  unfold mixtureRoutingMean
  apply Finset.sum_congr rfl
  intro h _
  rw [routingMean_pruning]

theorem sum_filterMap_zeros_real {α β : Type} (xs : List α) (project : α → Option β)
    (f : α → ℝ) (g : β → ℝ)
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

/-- The same concrete Kingman restriction identity for arbitrary real test functions. -/
theorem kingman_generator_pruning_real {α : Type} (keep : α → Bool)
    (test : List (Tree α) → ℝ)
    (hperm : ∀ xs ys, xs.Perm ys → test xs = test ys)
    (forest : List (Tree α)) :
    generator (fun xs => test (forestPrune keep xs)) forest =
      generator test (forestPrune keep forest) := by
  unfold generator
  rw [← retained_pair_clocks keep forest]
  apply sum_filterMap_zeros_real
  · intro q hq hnone
    change test (forestPrune keep (mergePair q)) - test (forestPrune keep forest) = 0
    rw [hperm _ _ (silent_merge_pruning keep forest q hq hnone)]
    exact sub_self _
  · intro q r _ hsome
    change test (forestPrune keep (mergePair q)) - test (forestPrune keep forest) =
      test (mergePair r) - test (forestPrune keep forest)
    rw [active_merge_pruning keep q r hsome]

end RootBlob.Coalescent
