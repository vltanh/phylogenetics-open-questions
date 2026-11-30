module
public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace SharedQuartet

open scoped BigOperators

abbrev State := Fin 4 → ℕ
abbrev Vector := Fin 3 → ℝ

def uniform : Vector := fun _ => 1 / 3
def basis (k : Fin 3) : Vector := fun j => if j = k then 1 else 0
def stochastic (p : Vector) : Prop :=
  (∀ k, 0 ≤ p k) ∧ p 0 + p 1 + p 2 = 1

def height (s : State) : ℕ := s 0 + s 1 + s 2 + s 3

def leader (s : State) : Fin 4 :=
  if s 1 ≤ s 0 ∧ s 2 ≤ s 0 ∧ s 3 ≤ s 0 then 0
  else if s 2 ≤ s 1 ∧ s 3 ≤ s 1 then 1
  else if s 3 ≤ s 2 then 2 else 3

def top (s : State) : ℕ := s (leader s)

def second (s : State) : Fin 4 :=
  if leader s ≠ 0 ∧ s 0 = top s then 0
  else if leader s ≠ 1 ∧ s 1 = top s then 1
  else if leader s ≠ 2 ∧ s 2 = top s then 2
  else if leader s ≠ 3 ∧ s 3 = top s then 3
  else leader s

def terminal (s : State) : Prop :=
  (s 0 = s 1 ∧ s 1 = s 2) ∨ (s 0 = s 1 ∧ s 1 = s 3) ∨
  (s 0 = s 2 ∧ s 2 = s 3) ∨ (s 1 = s 2 ∧ s 2 = s 3)

instance (s : State) : Decidable (terminal s) := inferInstanceAs (Decidable
  ((s 0 = s 1 ∧ s 1 = s 2) ∨ (s 0 = s 1 ∧ s 1 = s 3) ∨
   (s 0 = s 2 ∧ s 2 = s 3) ∨ (s 1 = s 2 ∧ s 2 = s 3)))

def moveOne (s : State) (i : Fin 4) (p : ℕ) : State := Function.update s i p
def moveTwo (s : State) (i j : Fin 4) (p q : ℕ) : State :=
  Function.update (Function.update s i p) j q

def splitIndex (i j : Fin 4) : Fin 3 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
     (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
          (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1
  else 2

inductive Parents where
  | one (p : ℕ) (z : ℝ)
  | two (p q : ℕ) (z w g r : ℝ)

def ParentStochastic : Parents → Prop
  | .one _ z => 0 ≤ z ∧ z ≤ 1
  | .two _ _ z w g r => (0 ≤ z ∧ z ≤ 1) ∧ (0 ≤ w ∧ w ≤ 1) ∧
      (0 ≤ g ∧ g ≤ 1) ∧ (0 ≤ r ∧ r ≤ 1)

def ParentLower (v : ℕ) : Parents → Prop
  | .one p _ => p < v
  | .two p q _ _ _ _ => p < v ∧ q < v

structure ValidNetwork (net : ℕ → Parents) : Prop where
  descending : ∀ v, 0 < v → ParentLower v (net v)
  probabilities : ∀ v, ParentStochastic (net v)

def sameLeft (g r : ℝ) : ℝ := g^2 + r*g*(1-g)
def sameRight (g r : ℝ) : ℝ := (1-g)^2 + r*g*(1-g)
def apart (g r : ℝ) : ℝ := (1-r)*g*(1-g)

inductive Step where
  | stop
  | unary (a : State)
  | binary (g : ℝ) (a b : State)
  | pair (z : ℝ) (k : Fin 3) (a : State)
  | hybrid (g r z w : ℝ) (k : Fin 3) (a b c d : State)

def stepValue (st : Step) (F : State → Vector) : Vector := fun k =>
  match st with
  | .stop => uniform k
  | .unary a => F a k
  | .binary g a b => g * F a k + (1-g) * F b k
  | .pair z j a => (1-z) * basis j k + z * F a k
  | .hybrid g r z w j a b c d =>
      (sameLeft g r*(1-z)+sameRight g r*(1-w))*basis j k +
      sameLeft g r*z*F a k + sameRight g r*w*F b k +
      apart g r*F c k + apart g r*F d k

def ChildrenLower (s : State) : Step → Prop
  | .stop => True
  | .unary a => height a < height s
  | .binary _ a b => height a < height s ∧ height b < height s
  | .pair _ _ a => height a < height s
  | .hybrid _ _ _ _ _ a b c d =>
      height a < height s ∧ height b < height s ∧
      height c < height s ∧ height d < height s

def StepStochastic : Step → Prop
  | .stop => True
  | .unary _ => True
  | .binary g _ _ => 0 ≤ g ∧ g ≤ 1
  | .pair z _ _ => 0 ≤ z ∧ z ≤ 1
  | .hybrid g r z w _ _ _ _ _ =>
      (0 ≤ z ∧ z ≤ 1) ∧ (0 ≤ w ∧ w ≤ 1) ∧
      (0 ≤ g ∧ g ≤ 1) ∧ (0 ≤ r ∧ r ≤ 1)

def continuationCount : Step → ℕ
  | .stop => 0
  | .unary _ => 1
  | .binary _ _ _ => 2
  | .pair _ _ _ => 1
  | .hybrid _ _ _ _ _ _ _ _ _ => 4

def InBox (V : ℕ) (s : State) : Prop := ∀ i, s i < V

def ChildrenWithin (V : ℕ) : Step → Prop
  | .stop => True
  | .unary a => InBox V a
  | .binary _ a b => InBox V a ∧ InBox V b
  | .pair _ _ a => InBox V a
  | .hybrid _ _ _ _ _ a b c d => InBox V a ∧ InBox V b ∧ InBox V c ∧ InBox V d

def rawStep (net : ℕ → Parents) (s : State) : Step :=
  if terminal s then .stop
  else if leader s = second s then
    match net (top s) with
    | .one p _ => .unary (moveOne s (leader s) p)
    | .two p q _ _ g _ => .binary g (moveOne s (leader s) p) (moveOne s (leader s) q)
  else
    match net (top s) with
    | .one p z => .pair z (splitIndex (leader s) (second s))
        (moveTwo s (leader s) (second s) p p)
    | .two p q z w g r => .hybrid g r z w (splitIndex (leader s) (second s))
        (moveTwo s (leader s) (second s) p p)
        (moveTwo s (leader s) (second s) q q)
        (moveTwo s (leader s) (second s) p q)
        (moveTwo s (leader s) (second s) q p)

def eval (net : ℕ → Parents) : ℕ → State → Vector
  | 0, _ => uniform
  | n+1, s => stepValue (rawStep net s) (eval net n)

def solved (net : ℕ → Parents) (s : State) : Vector := eval net (height s + 1) s

def satisfies (net : ℕ → Parents) (F : State → Vector) : Prop :=
  ∀ s, F s = stepValue (rawStep net s) F

inductive GeneTree where
  | leaf (i : Fin 4)
  | fork (a b : GeneTree)
  deriving DecidableEq

def leafSet : GeneTree → Finset (Fin 4)
  | .leaf i => {i}
  | .fork a b => leafSet a ∪ leafSet b

def hasClade (C : Finset (Fin 4)) : GeneTree → Prop
  | .leaf i => C = {i}
  | .fork a b => C = leafSet (.fork a b) ∨ hasClade C a ∨ hasClade C b

inductive Completion (t : GeneTree) : GeneTree → Prop where
  | base : Completion t t
  | left {u : GeneTree} (h : Completion t u) (v : GeneTree) : Completion t (.fork u v)
  | right {u : GeneTree} (h : Completion t u) (v : GeneTree) : Completion t (.fork v u)

end SharedQuartet

-- END SHARED DEFINITIONS

namespace SharedQuartetChallenge

open SharedQuartet
open scoped BigOperators

/- Lemma 2.1: first-pair clade persists -/
theorem completed_pair_remains_clade (a b : Fin 4) (t : GeneTree)
    (h : Completion (.fork (.leaf a) (.leaf b)) t) : hasClade {a,b} t := by
  sorry

/- Lemma 2.1: complementary pairs give same quartet -/
theorem disjoint_pairs_same_split (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    splitIndex a b = splitIndex c d := by
  sorry

/- Lemma 2.2: equal stochastic coordinates are uniform -/
theorem exchangeable_uniform (p : Vector) (h : stochastic p)
    (h01 : p 0 = p 1) (h12 : p 1 = p 2) : p = uniform := by
  sorry

/- Lemma 3.1: selected maximal group is complete -/
theorem selected_group_complete (s : State) (ht : ¬ terminal s) (i : Fin 4)
    (hi : s i = top s) : i = leader s ∨ i = second s := by
  sorry

/- Lemma 3.1: concrete continuation height decreases -/
theorem raw_step_lower (net : ℕ → Parents) (hn : ValidNetwork net) (s : State) :
    ChildrenLower s (rawStep net s) := by
  sorry

/- Lemma 3.1: concrete continuations stay inside vertex box -/
theorem raw_step_closed (net : ℕ → Parents) (hn : ValidNetwork net) (V : ℕ)
    (s : State) (hs : InBox V s) : ChildrenWithin V (rawStep net s) := by
  sorry

/- Lemma 3.2: pair-routing mass -/
theorem routing_mass (g r : ℝ) : sameLeft g r + sameRight g r + 2*apart g r = 1 := by
  sorry

/- Lemma 3.2: pair-routing nonnegativity -/
theorem routing_nonnegative (g r : ℝ) (hg : 0 ≤ g ∧ g ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ sameLeft g r ∧ 0 ≤ sameRight g r ∧ 0 ≤ apart g r := by
  sorry

/- Lemma 3.2: pair-reticulation total mass -/
theorem hybrid_mass (g r z w : ℝ) :
    sameLeft g r*(1-z)+sameRight g r*(1-w)+sameLeft g r*z+sameRight g r*w+
    apart g r+apart g r = 1 := by
  sorry

/- Lemma 3.2: every concrete step preserves stochasticity -/
theorem step_preserves_stochastic (st : Step) (hg : StepStochastic st)
    (F : State → Vector) (hF : ∀ s, stochastic (F s)) :
    stochastic (stepValue st F) := by
  sorry

/- Theorem 4.1: finite unrollings are stochastic -/
theorem eval_stochastic (net : ℕ → Parents) (hn : ValidNetwork net)
    (n : ℕ) (s : State) : stochastic (eval net n s) := by
  sorry

/- Theorem 4.1: finite-fuel stabilization -/
theorem eval_stable (net : ℕ → Parents) (hn : ValidNetwork net)
    (n m : ℕ) (s : State) (hs : height s < n) : eval net n s = eval net (n+m) s := by
  sorry

/- Theorem 4.1: stabilized evaluator satisfies recurrence -/
theorem solved_satisfies (net : ℕ → Parents) (hn : ValidNetwork net) :
    satisfies net (solved net) := by
  sorry

/- Theorem 4.1: unique exact recurrence solution -/
theorem unique_solution (net : ℕ → Parents) (hn : ValidNetwork net) :
    ∃! F : State → Vector, satisfies net F := by
  sorry

/- Theorem 4.1: exact solution is stochastic -/
theorem solved_stochastic (net : ℕ → Parents) (hn : ValidNetwork net) (s : State) :
    stochastic (solved net s) := eval_stochastic net hn _ s

theorem state_count (V : ℕ) : Fintype.card (Fin 4 → Fin V) = V^4 := by
  sorry

/- Theorem 4.2: exact labelled state count -/
theorem state_count (V : ℕ) : Fintype.card (Fin 4 → Fin V) = V^4 := by
  sorry

/- Theorem 4.2: finite table cardinality bound -/
theorem table_cardinality_bound (V : ℕ) (R : Finset State)
    (hR : ∀ s ∈ R, InBox V s) : R.card ≤ V^4 := by
  sorry

/- Theorem 4.2: at most four continuations per cached state -/
theorem table_continuation_bound (R : Finset State) (net : ℕ → Parents) :
    (∑ s ∈ R, continuationCount (rawStep net s)) ≤ 4 * R.card := by
  sorry

/- Theorem 4.2: at most 4 V^4 continuation terms -/
theorem all_table_work_bound (V : ℕ) (R : Finset State) (net : ℕ → Parents)
    (hR : ∀ s ∈ R, InBox V s) :
    (∑ s ∈ R, continuationCount (rawStep net s)) ≤ 4 * V^4 := by
  sorry

end SharedQuartetChallenge
