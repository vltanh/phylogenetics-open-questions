import Mathlib

noncomputable section

open scoped BigOperators

namespace CompactPropagation

abbrev Point (d : ℕ) := Fin d → ℝ

inductive GateKind where
  | leaf | hull | minkowski
  deriving DecidableEq

structure PropagationCircuit (G E : Type) (d : ℕ) where
  root : G
  kind : G → GateKind
  parent : E → G
  child : E → G
  leafPolytope : G → Set (Point d)

noncomputable def incoming {G E : Type} [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (g : G) : Finset E :=
  Finset.univ.filter (fun e => C.child e = g)

noncomputable def outgoing {G E : Type} [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (g : G) : Finset E :=
  Finset.univ.filter (fun e => C.parent e = g)

def CircuitValid {G E : Type} [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (rank : G → ℕ) : Prop :=
  (∀ e, rank (C.parent e) < rank (C.child e)) ∧
  (∀ g, C.kind g = .leaf → outgoing C g = ∅) ∧
  (∀ g, C.kind g ≠ .leaf → (outgoing C g).Nonempty) ∧
  (∀ g, C.kind g = .leaf → (C.leafPolytope g).Nonempty ∧ Convex ℝ (C.leafPolytope g))

def CircuitValue {G E : Type} [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (P : G → Set (Point d)) : Prop :=
  ∀ g, P g = match C.kind g with
    | .leaf => C.leafPolytope g
    | .hull => convexHull ℝ {x | ∃ e ∈ outgoing C g, x ∈ P (C.child e)}
    | .minkowski => {x | ∃ values : E → Point d,
        (∀ e ∈ outgoing C g, values e ∈ P (C.child e)) ∧
        x = ∑ e ∈ outgoing C g, values e}

noncomputable def gateMass {G E : Type} [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (y : E → ℝ) (g : G) : ℝ :=
  (if g = C.root then 1 else 0) + ∑ e ∈ incoming C g, y e

def FlowFeasible {G E : Type} [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (y : E → ℝ) (z : G → Point d) : Prop :=
  (∀ e, 0 ≤ y e) ∧ ∀ g, match C.kind g with
    | .leaf => z g ∈ (fun p => gateMass C y g • p) '' C.leafPolytope g
    | .hull => (∑ e ∈ outgoing C g, y e) = gateMass C y g
    | .minkowski => ∀ e ∈ outgoing C g, y e = gateMass C y g

noncomputable def flowPoint {G E : Type} [Fintype G] {d : ℕ}
    (C : PropagationCircuit G E d) (z : G → Point d) : Point d :=
  ∑ g ∈ Finset.univ.filter (fun g => C.kind g = .leaf), z g

noncomputable def dot {d : ℕ} (u x : Point d) : ℝ :=
  ∑ j, u j * x j

def UpperPotentials {G E : Type} [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (leaf : G → Point d)
    (u : Point d) (p : G → ℝ) : Prop :=
  ∀ g, match C.kind g with
    | .leaf => dot u (leaf g) ≤ p g
    | .hull => ∀ e ∈ outgoing C g, p (C.child e) ≤ p g
    | .minkowski => (∑ e ∈ outgoing C g, p (C.child e)) ≤ p g

def IsVertexOf {d : ℕ} (P : Set (Point d)) (x : Point d) : Prop :=
  x ∈ P ∧ ∀ a ∈ P, ∀ b ∈ P, ∀ t : ℝ,
    0 < t → t < 1 → x = t • a + (1 - t) • b → a = x ∧ b = x

def endpoint {d : ℕ} (lo hi : Point d) (upper : Fin d → Bool) (j : Fin d) : ℝ :=
  cond (upper j) (hi j) (lo j)

def fiber {d : ℕ} (P : Set (Point d)) (lo hi : Point d)
    (B : Finset (Fin d)) (upper : Fin d → Bool) : Set (Point d) :=
  {x | x ∈ P ∧ ∀ j ∈ B, x j = endpoint lo hi upper j}

noncomputable def prefixScore {d : ℕ} (B : Finset (Fin d)) (upper : Fin d → Bool)
    (x : Point d) : ℝ :=
  ∑ j ∈ B, (cond (upper j) (x j) (-x j))

noncomputable def cutSize {n d : ℕ} (u v : Fin d → Fin n) (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun j => s (u j) ≠ s (v j))).card

def sign (b : Bool) : ℤ := cond b 1 (-1)

def radius (K : ℕ) : ℕ := 2 * K - 1

def incidenceColumn {n d : ℕ} (u v : Fin d → Fin n) (i : Fin n) (j : Fin d) :
    ℤ :=
  (if u j = i then 1 else 0) - (if v j = i then 1 else 0)

noncomputable def translatedCutPoint {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ)
    (s : Fin n → Bool) : Point d :=
  fun j => (radius K : ℝ) + ((sign (s (u j)) - sign (s (v j)) : ℤ) : ℝ)

noncomputable def signedAxisPoint {d : ℕ} (K : ℕ) (j : Fin d) (positive : Bool) : Point d :=
  fun i => (radius K : ℝ) +
    (if i = j then ((sign positive : ℤ) : ℝ) * (radius K : ℝ) else 0)

def crossPoints (d K : ℕ) : Set (Point d) :=
  {x | ∃ j : Fin d, ∃ positive : Bool, x = signedAxisPoint K j positive}

def hardPolytope {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ) : Set (Point d) :=
  convexHull ℝ (Set.range (translatedCutPoint u v K) ∪ crossPoints d K)

structure LayerArc (S : Type) (d : ℕ) where
  tail : S
  head : S
  weight : Fin d → ℕ

def pathImages {S : Type} {d : ℕ} :
    List (List (LayerArc S d)) → S → S → Set (Point d)
  | [], a, b => {x | a = b ∧ x = 0}
  | row :: rest, a, b =>
      {x | ∃ e ∈ row, e.tail = a ∧ ∃ y ∈ pathImages rest e.head b,
        x = (fun j => (e.weight j : ℝ)) + y}

def unitOrZero {d : ℕ} (w : Fin d → ℕ) : Prop :=
  w = 0 ∨ ∃ j : Fin d, ∀ i, w i = if i = j then 1 else 0

end CompactPropagation
