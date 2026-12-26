import Mathlib

noncomputable section

open scoped BigOperators

namespace CompactPropagationChallenge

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

/-- Theorem 1: the simultaneous gate-flow formulation projects to the root. -/
theorem gate_flow_exact {G E : Type} [Fintype G] [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (rank : G → ℕ) (P : G → Set (Point d))
    (hvalid : CircuitValid C rank) (hvalue : CircuitValue C P) :
    {x | ∃ y z, FlowFeasible C y z ∧ x = flowPoint C z} = P C.root := by
  sorry

/-- Section 2: one upper-potential constraint per gate operation describes the normal cone. -/
theorem normal_cone_from_gate_potentials {G E : Type}
    [Fintype G] [Fintype E] [DecidableEq G] {d : ℕ}
    (C : PropagationCircuit G E d) (rank : G → ℕ) (P : G → Set (Point d))
    (leaf : G → Point d) (x u : Point d)
    (hvalid : CircuitValid C rank) (hvalue : CircuitValue C P)
    (hpoints : ∀ g, C.kind g = .leaf → C.leafPolytope g = {leaf g})
    (hx : x ∈ P C.root) :
    (∀ y ∈ P C.root, dot u y ≤ dot u x) ↔
      ∃ p, UpperPotentials C leaf u p ∧ p C.root = dot u x := by
  sorry

/-- Theorem 2: the single support test for a prescribed endpoint prefix. -/
theorem prefix_support_test {d : ℕ} (P : Set (Point d)) (lo hi : Point d)
    (B : Finset (Fin d)) (upper : Fin d → Bool)
    (hbox : ∀ x ∈ P, ∀ j ∈ B, lo j ≤ x j ∧ x j ≤ hi j) :
    (fiber P lo hi B upper).Nonempty ↔
      ∃ x ∈ P, prefixScore B upper x =
        ∑ j ∈ B, (cond (upper j) (hi j) (-lo j)) := by
  sorry

/-- Theorem 2: each endpoint fiber contributes exactly its root vertices. -/
theorem endpoint_fiber_vertices {d : ℕ} (P : Set (Point d)) (lo hi : Point d)
    (B : Finset (Fin d)) (upper : Fin d → Bool) (x : Point d)
    (hbox : ∀ y ∈ P, ∀ j ∈ B, lo j ≤ y j ∧ y j ≤ hi j) :
    IsVertexOf (fiber P lo hi B upper) x ↔
      IsVertexOf P x ∧ ∀ j ∈ B, x j = endpoint lo hi upper j := by
  sorry

/-- Theorem 3: the incidence image has L1 norm twice the cut size. -/
theorem cut_norm_identity {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ)
    (s : Fin n → Bool) :
    (∑ j, |translatedCutPoint u v K s j - (radius K : ℝ)|) =
      2 * (cutSize u v s : ℝ) := by
  sorry

/-- Theorem 3: a width-six unit-label layered graph realizes the hard summaries. -/
theorem layered_cut_realization {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ)
    (hloop : ∀ j, u j ≠ v j) (hK : 2 ≤ K) (hKd : K ≤ d) :
    ∃ (arcs : List (List (LayerArc (Fin 6) d))) (a b : Fin 6),
      arcs.length ≤ (max n d + 2) * (2 * d * K + 2) ∧
      (∀ row ∈ arcs, row.length ≤ 6 ∧
        row.Pairwise (fun e f => e.tail ≠ f.tail ∨ e.head ≠ f.head) ∧
        ∀ e ∈ row, unitOrZero e.weight) ∧
      pathImages arcs a b = Set.range (translatedCutPoint u v K) ∪ crossPoints d K := by
  sorry

/-- Theorem 3: every listed axis point is exposed, and completeness detects Max Cut. -/
theorem listed_vertices_complete_iff {n d : ℕ} (u v : Fin d → Fin n) (K : ℕ)
    (hK : 2 ≤ K) (hKd : K ≤ d) :
    crossPoints d K ⊆ {x | IsVertexOf (hardPolytope u v K) x} ∧
    ({x | IsVertexOf (hardPolytope u v K) x} = crossPoints d K ↔
      ∀ s : Fin n → Bool, cutSize u v s < K) := by
  sorry

end CompactPropagationChallenge
