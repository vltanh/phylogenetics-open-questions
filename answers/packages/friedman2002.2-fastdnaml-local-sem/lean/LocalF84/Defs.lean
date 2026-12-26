import Mathlib

open scoped BigOperators

namespace LocalF84

noncomputable section

abbrev Base := Fin 4
abbrev State (V : Type*) := V → Base

structure Model where
  pi : Base → ℝ
  positivePi : ∀ a, 0 < pi a
  sumPi : ∑ a, pi a = 1
  xv : ℝ
  positiveXv : 0 < xv
  boundedXv : xv ≤ 1

def purine (a : Base) : Bool := decide (a.val % 2 = 0)

def pool (m : Model) (a b : Base) : ℝ :=
  if purine a = purine b then
    m.pi b / (∑ k, if purine k = purine a then m.pi k else 0)
  else 0

def f84 (m : Model) (rate time : ℝ) (a b : Base) : ℝ :=
  let zGlobal := Real.exp (-(m.xv * rate * time))
  let identity := Real.exp (-(rate * time))
  (1 - zGlobal) * m.pi b + (zGlobal - identity) * pool m a b +
    identity * (if a = b then 1 else 0)

structure Branch (V : Type*) where
  left : V
  right : V
  time : ℝ

structure Move (V : Type*) where
  pivot : V
  pruned : V
  neighborA : V
  neighborB : V
  graftC : V
  graftD : V
  retained : List (Branch V)
  oldTime : Fin 4 → ℝ

def removed {V : Type*} (m : Move V) (i : Fin 4) : Branch V :=
  (![⟨m.pivot, m.neighborA, m.oldTime 0⟩,
    ⟨m.pivot, m.neighborB, m.oldTime 1⟩,
    ⟨m.graftC, m.graftD, m.oldTime 2⟩,
    ⟨m.pivot, m.pruned, m.oldTime 3⟩]) i

def added {V : Type*} (m : Move V) (time : Fin 4 → ℝ) (i : Fin 4) : Branch V :=
  (![⟨m.neighborA, m.neighborB, time 0⟩,
    ⟨m.pivot, m.graftC, time 1⟩,
    ⟨m.pivot, m.graftD, time 2⟩,
    ⟨m.pivot, m.pruned, time 3⟩]) i

def before {V : Type*} (m : Move V) : List (Branch V) :=
  m.retained ++ List.ofFn (removed m)

def after {V : Type*} (m : Move V) (time : Fin 4 → ℝ) : List (Branch V) :=
  m.retained ++ List.ofFn (added m time)

structure Pattern (V : Type*) where
  allow : V → Finset Base
  nonempty : ∀ x, (allow x).Nonempty
  rate : ℝ
  positiveRate : 0 < rate
  weight : ℝ
  nonnegativeWeight : 0 ≤ weight

def symmetricFactor {V : Type*} (m : Model) (r : ℝ) (e : Branch V)
    (state : State V) : ℝ :=
  f84 m r e.time (state e.left) (state e.right) / m.pi (state e.right)

noncomputable def mass {V : Type*} [Fintype V] [DecidableEq V]
    (m : Model) (p : Pattern V) (edges : List (Branch V)) (state : State V) : ℝ :=
  (∏ x : V, if state x ∈ p.allow x then m.pi (state x) else 0) *
    (edges.map (fun e => symmetricFactor m p.rate e state)).prod

noncomputable def observed {V : Type*} [Fintype V] [DecidableEq V]
    (m : Model) (p : Pattern V) (edges : List (Branch V)) : ℝ :=
  ∑ state : State V, mass m p edges state

noncomputable def posterior {V : Type*} [Fintype V] [DecidableEq V]
    (m : Model) (p : Pattern V) (edges : List (Branch V)) (state : State V) : ℝ :=
  mass m p edges state / observed m p edges

noncomputable def pairTable {V : Type*} [Fintype V] [DecidableEq V]
    (m : Model) (p : Pattern V) (edges : List (Branch V)) (x y : V)
    (a b : Base) : ℝ :=
  ∑ state : State V, if state x = a ∧ state y = b then posterior m p edges state else 0

noncomputable def edgeScore {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (m : Model) (patterns : S → Pattern V) (reference : List (Branch V))
    (edge : Branch V) : ℝ :=
  ∑ s, (patterns s).weight * (∑ a, ∑ b,
    pairTable m (patterns s) reference edge.left edge.right a b *
      Real.log (f84 m (patterns s).rate edge.time a b / m.pi b))

noncomputable def delta {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (m : Model) (patterns : S → Pattern V) (move : Move V) (time : Fin 4 → ℝ) : ℝ :=
  (∑ i, edgeScore m patterns (before move) (added move time i)) -
  ∑ i, edgeScore m patterns (before move) (removed move i)

noncomputable def logFit {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S]
    (m : Model) (patterns : S → Pattern V) (edges : List (Branch V)) : ℝ :=
  ∑ s, (patterns s).weight * Real.log (observed m (patterns s) edges)

end

end LocalF84
