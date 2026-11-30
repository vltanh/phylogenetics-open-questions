module
public import SharedQuartet.Main

@[expose] public section

namespace SharedQuartetChallenge

open SharedQuartet
open scoped BigOperators

/- Lemma 2.1: first-pair clade persists -/
theorem completed_pair_remains_clade (a b : Fin 4) (t : GeneTree)
    (h : Completion (.fork (.leaf a) (.leaf b)) t) : hasClade {a,b} t := by
  exact SharedQuartet.completed_pair_remains_clade a b t h

/- Lemma 2.1: complementary pairs give same quartet -/
theorem disjoint_pairs_same_split (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    splitIndex a b = splitIndex c d := by
  exact SharedQuartet.disjoint_pairs_same_split a b c d hab hac had hbc hbd hcd

/- Lemma 2.2: equal stochastic coordinates are uniform -/
theorem exchangeable_uniform (p : Vector) (h : stochastic p)
    (h01 : p 0 = p 1) (h12 : p 1 = p 2) : p = uniform := by
  exact SharedQuartet.exchangeable_uniform p h h01 h12

/- Lemma 3.1: selected maximal group is complete -/
theorem selected_group_complete (s : State) (ht : ¬ terminal s) (i : Fin 4)
    (hi : s i = top s) : i = leader s ∨ i = second s := by
  exact SharedQuartet.selected_group_complete s ht i hi

/- Lemma 3.1: concrete continuation height decreases -/
theorem raw_step_lower (net : ℕ → Parents) (hn : ValidNetwork net) (s : State) :
    ChildrenLower s (rawStep net s) := by
  exact SharedQuartet.raw_step_lower net hn s

/- Lemma 3.1: concrete continuations stay inside vertex box -/
theorem raw_step_closed (net : ℕ → Parents) (hn : ValidNetwork net) (V : ℕ)
    (s : State) (hs : InBox V s) : ChildrenWithin V (rawStep net s) := by
  exact SharedQuartet.raw_step_closed net hn V s hs

/- Lemma 3.2: pair-routing mass -/
theorem routing_mass (g r : ℝ) : sameLeft g r + sameRight g r + 2*apart g r = 1 := by
  exact SharedQuartet.routing_mass g r

/- Lemma 3.2: pair-routing nonnegativity -/
theorem routing_nonnegative (g r : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ sameLeft g r ∧ 0 ≤ sameRight g r ∧ 0 ≤ apart g r := by
  exact SharedQuartet.routing_nonnegative g r hg hr

/- Lemma 3.2: pair-reticulation total mass -/
theorem hybrid_mass (g r z w : ℝ) :
    sameLeft g r*(1-z)+sameRight g r*(1-w)+sameLeft g r*z+sameRight g r*w+
    apart g r+apart g r = 1 := by
  exact SharedQuartet.hybrid_mass g r z w

/- Lemma 3.2: every concrete step preserves stochasticity -/
theorem step_preserves_stochastic (st : Step) (hg : StepStochastic st)
    (F : State → Vector) (hF : ∀ s, stochastic (F s)) :
    stochastic (stepValue st F) := by
  exact SharedQuartet.step_preserves_stochastic st hg F hF

/- Theorem 4.1: finite unrollings are stochastic -/
theorem eval_stochastic (net : ℕ → Parents) (hn : ValidNetwork net)
    (n : ℕ) (s : State) : stochastic (eval net n s) := by
  exact SharedQuartet.eval_stochastic net hn n s

/- Theorem 4.1: finite-fuel stabilization -/
theorem eval_stable (net : ℕ → Parents) (hn : ValidNetwork net)
    (n m : ℕ) (s : State) (hs : height s < n) : eval net n s = eval net (n+m) s := by
  exact SharedQuartet.eval_stable net hn n m s hs

/- Theorem 4.1: stabilized evaluator satisfies recurrence -/
theorem solved_satisfies (net : ℕ → Parents) (hn : ValidNetwork net) :
    satisfies net (solved net) := by
  exact SharedQuartet.solved_satisfies net hn

/- Theorem 4.1: unique exact recurrence solution -/
theorem unique_solution (net : ℕ → Parents) (hn : ValidNetwork net) :
    ∃! F : State → Vector, satisfies net F := by
  exact SharedQuartet.unique_solution net hn

/- Theorem 4.1: exact solution is stochastic -/
theorem solved_stochastic (net : ℕ → Parents) (hn : ValidNetwork net) (s : State) :
    stochastic (solved net s) := eval_stochastic net hn _ s

theorem state_count (V : ℕ) : Fintype.card (Fin 4 → Fin V) = V^4 := by
  exact SharedQuartet.solved_stochastic net hn s

/- Theorem 4.2: exact labelled state count -/
theorem state_count (V : ℕ) : Fintype.card (Fin 4 → Fin V) = V^4 := by
  exact SharedQuartet.state_count V

/- Theorem 4.2: finite table cardinality bound -/
theorem table_cardinality_bound (V : ℕ) (R : Finset State)
    (hR : ∀ s ∈ R, InBox V s) : R.card ≤ V^4 := by
  exact SharedQuartet.table_cardinality_bound V R hR

/- Theorem 4.2: at most four continuations per cached state -/
theorem table_continuation_bound (R : Finset State) (net : ℕ → Parents) :
    (∑ s ∈ R, continuationCount (rawStep net s)) ≤ 4 * R.card := by
  exact SharedQuartet.table_continuation_bound R net

/- Theorem 4.2: at most 4 V^4 continuation terms -/
theorem all_table_work_bound (V : ℕ) (R : Finset State) (net : ℕ → Parents)
    (hR : ∀ s ∈ R, InBox V s) :
    (∑ s ∈ R, continuationCount (rawStep net s)) ≤ 4 * V^4 := by
  exact SharedQuartet.all_table_work_bound V R net hR

end SharedQuartetChallenge
