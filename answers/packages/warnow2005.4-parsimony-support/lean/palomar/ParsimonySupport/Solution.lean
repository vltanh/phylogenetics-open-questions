/- Draft solution target. Lean compilation and all six proof obligations are deferred. -/
module

public import Mathlib

@[expose] public section

namespace ParsimonySupportChallenge

inductive Shape (V : Type)
  | leaf (port : V)
  | fork (left right : Shape V)
  deriving DecidableEq

def Shape.leaves {V : Type} : Shape V → List V
  | .leaf v => [v]
  | .fork l r => l.leaves ++ r.leaves

def Shape.replace {V : Type} (g : V → Shape V) : Shape V → Shape V
  | .leaf v => g v
  | .fork l r => .fork (l.replace g) (r.replace g)

/-- Find a port and reroot the resolver next to that port. -/
def Shape.turn {V : Type} [DecidableEq V] (port : V) :
    Shape V → Shape V → Option (Shape V)
  | .leaf u, rest => if port = u then some rest else none
  | .fork l r, rest =>
      match l.turn port (.fork r rest) with
      | some view => some view
      | none => r.turn port (.fork l rest)

def Shape.view {V : Type} [DecidableEq V] (shape : Shape V) (anchor port : V) : Shape V :=
  if port = anchor then shape else (shape.turn port (.leaf anchor)).getD shape

structure Scaffold (n : ℕ) where
  graph : SimpleGraph (Fin n)
  tree : graph.IsTree
  ports : Fin n → Finset (Fin n)
  mem_ports : ∀ v u, u ∈ ports v ↔ graph.Adj v u
  no_degree_two : ∀ v, (ports v).card = 1 ∨ 3 ≤ (ports v).card
  at_least_three_taxa : 3 ≤ (Finset.univ.filter fun v => (ports v).card = 1).card
  anchor : Fin n → Fin n
  anchor_mem : ∀ v, anchor v ∈ ports v
  root : Fin n
  root_leaf : (ports root).card = 1

def Scaffold.legal {n : ℕ} (T : Scaffold n) (v : Fin n) (shape : Shape (Fin n)) : Prop :=
  shape.leaves.Perm ((T.ports v).erase (T.anchor v)).toList

structure Refinement {n : ℕ} (T : Scaffold n) where
  choice : Fin n → Shape (Fin n)
  legal : ∀ v, 3 ≤ (T.ports v).card → T.legal v (choice v)

structure Message (r : ℕ) where
  cost : ℕ
  states : Finset (Fin r)

def Message.merge {r : ℕ} (a b : Message r) : Message r :=
  let joint := a.states ∩ b.states
  if joint.Nonempty then ⟨a.cost + b.cost, joint⟩
  else ⟨a.cost + b.cost + 1, a.states ∪ b.states⟩

def Shape.eval {V : Type} {r : ℕ} (input : V → Message r) : Shape V → Message r
  | .leaf v => input v
  | .fork l s => (l.eval input).merge (s.eval input)

def branch {n : ℕ} (T : Scaffold n) (x : Refinement T) : ℕ → Fin n → Fin n → Shape (Fin n)
  | 0, v, _ => .leaf v
  | fuel + 1, v, u =>
      if (T.ports v).card = 1 then .leaf v
      else ((x.choice v).view (T.anchor v) u).replace (fun w => branch T x fuel w v)

def expanded {n : ℕ} (T : Scaffold n) (x : Refinement T) : Shape (Fin n) :=
  .fork (.leaf T.root) (branch T x n (T.anchor T.root) T.root)

abbrev Character (n r : ℕ) := Fin n → Fin r

def fit {n r : ℕ} (c : Character n r) (shape : Shape (Fin n)) : Message r :=
  shape.eval fun v => ⟨0, {c v}⟩

def score {n r : ℕ} (T : Scaffold n) (c : Character n r) (x : Refinement T) : ℕ :=
  (fit c (expanded T x)).cost

/-- Cost among assignments fixing the root state of this binary tree. -/
def ancestralCost {n r : ℕ} (c : Character n r) : Shape (Fin n) → Fin r → WithTop ℕ
  | .leaf v, a => if a = c v then 0 else ⊤
  | .fork l t, a =>
      (Finset.univ.inf fun b : Fin r => ancestralCost c l b + (if a = b then 0 else 1)) +
      (Finset.univ.inf fun b : Fin r => ancestralCost c t b + (if a = b then 0 else 1))

def reachable {n r : ℕ} (T : Scaffold n) (c : Character n r) :
    ℕ → Fin n → Fin n → Set (Finset (Fin r))
  | 0, _, _ => ∅
  | fuel + 1, v, u =>
      if (T.ports v).card = 1 then {S | S = {c v}}
      else {S | ∃ shape : Shape (Fin n), T.legal v shape ∧
        ∃ input : Fin n → Finset (Fin r),
          (∀ w ∈ (T.ports v).erase u, input w ∈ reachable T c fuel w v) ∧
          (((shape.view (T.anchor v) u).eval fun w => ⟨0, input w⟩).states = S)}

def increment {n r : ℕ} (T : Scaffold n) (v : Fin n)
    (shape : Shape (Fin n)) (input : Fin n → Finset (Fin r)) : ℕ :=
  ((Shape.fork (.leaf (T.anchor v)) shape).eval fun w => ⟨0, input w⟩).cost

def localSupport {n r : ℕ} (T : Scaffold n) (c : Character n r) : Set (Fin n) :=
  {v | 4 ≤ (T.ports v).card ∧
    ∃ s t : Shape (Fin n), T.legal v s ∧ T.legal v t ∧
      ∃ input : Fin n → Finset (Fin r),
        (∀ u ∈ T.ports v, input u ∈ reachable T c n u v) ∧
        increment T v s input ≠ increment T v t input}

def support {n r : ℕ} (T : Scaffold n) (c : Character n r) : Set (Fin n) :=
  {v | 4 ≤ (T.ports v).card ∧
    ∃ x y : Refinement T,
      (∀ w, w ≠ v → x.choice w = y.choice w) ∧ score T c x ≠ score T c y}

noncomputable def splice {n : ℕ} {T : Scaffold n} (D : Set (Fin n))
    (x baseline : Refinement T) : Refinement T := by
  classical
  refine ⟨fun v => if v ∈ D then x.choice v else baseline.choice v, ?_⟩
  intro v hv
  by_cases h : v ∈ D
  · simpa [h] using x.legal v hv
  · simpa [h] using baseline.legal v hv

noncomputable def factor {n r : ℕ} (T : Scaffold n) (c : Character n r)
    (baseline x : Refinement T) : ℕ :=
  score T c (splice (localSupport T c) x baseline)

def interaction {n r k : ℕ} (T : Scaffold n)
    (c : Fin k → Character n r) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ j, u ∈ localSupport T (c j) ∧ v ∈ localSupport T (c j)
  symm := by
    constructor
    intro u v h
    obtain ⟨hne, j, hu, hv⟩ := h
    exact ⟨Ne.symm hne, j, hv, hu⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def update (n : ℕ) (x : Fin n → ℕ) (v : Fin n) (label : ℕ) : Fin n → ℕ :=
  fun u => if u = v then label else x u

/-- Fitch computes the minimum of the ancestral-state costs. -/
theorem fitch_is_ancestral_min {n r : ℕ} (T : Scaffold n) (c : Character n r)
    (x : Refinement T) :
    (score T c x : WithTop ℕ) =
      Finset.univ.inf (ancestralCost c (expanded T x)) := by
  sorry

/-- Lemma 1. The result of the directed recurrence is attained. -/
theorem reachable_iff {n r : ℕ} (T : Scaffold n) (c : Character n r)
    (v u : Fin n) (h : u ∈ T.ports v) (A : Finset (Fin r)) :
    A ∈ reachable T c n v u ↔
      ∃ x : Refinement T, (fit c (branch T x n v u)).states = A := by
  sorry

/-- Lemma 1. All ports at a vertex can be realized together. -/
theorem reachable_together {n r : ℕ} (T : Scaffold n) (c : Character n r)
    (v : Fin n) (input : Fin n → Finset (Fin r))
    (h : ∀ u ∈ T.ports v, input u ∈ reachable T c n u v) :
    ∃ x : Refinement T, ∀ u ∈ T.ports v, (fit c (branch T x n u v)).states = input u := by
  sorry

/-- Theorem 2. The local test recovers the exact support. -/
theorem localSupport_eq_support {n r : ℕ} (T : Scaffold n) (c : Character n r) :
    localSupport T c = support T c := by
  sorry

/-- Theorem 3. The factor sum is the actual common-tree score. -/
theorem factorization {n r k : ℕ} (T : Scaffold n) (c : Fin k → Character n r)
    (baseline x : Refinement T) :
    (∑ j, factor T (c j) baseline x) = ∑ j, score T (c j) x := by
  sorry

/-- Theorem 3. A minimizer of the factors is a minimizer of the actual score. -/
theorem factor_minimizer {n r k : ℕ} (T : Scaffold n) (c : Fin k → Character n r)
    (baseline x : Refinement T)
    (best : ∀ y : Refinement T,
      (∑ j, factor T (c j) baseline x) ≤ ∑ j, factor T (c j) baseline y) :
    ∀ y : Refinement T, (∑ j, score T (c j) x) ≤ ∑ j, score T (c j) y := by
  intro y
  rw [← factorization T c baseline x, ← factorization T c baseline y]
  exact best y

/-- Theorem 3. One elimination step attains the reduced objective. -/
theorem eliminate_one {n : ℕ} (v : Fin n) (choices : Finset ℕ) (h : choices.Nonempty)
    (scoreRest scoreBucket : (Fin n → ℕ) → ℕ) (x : Fin n → ℕ)
    (independent : ∀ a, scoreRest (update n x v a) = scoreRest x) :
    ∃ best ∈ choices,
      ∀ a ∈ choices, scoreRest x + scoreBucket (update n x v best) ≤
        scoreRest (update n x v a) + scoreBucket (update n x v a) := by
  sorry

end ParsimonySupportChallenge
