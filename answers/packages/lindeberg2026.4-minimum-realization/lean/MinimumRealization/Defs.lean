module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Extension.Linear
public import Mathlib.Tactic
public noncomputable section
namespace MinimumRealization

/-- The order is oriented from descendant to ancestor. Its finite Hasse DAG is a witness. -/
structure Model (X : Type) (m : ℕ) where
  below : Fin m → Fin m → Prop
  refl : ∀ v, below v v
  trans : ∀ {u v w}, below u v → below v w → below u w
  antisymm : ∀ {u v}, below u v → below v u → u = v
  leaf : X ↪ Fin m
  sinks : ∀ v, (∃ x, leaf x = v) ↔ (∀ u, below u v → u = v)

abbrev Constraints (X : Type) := Finset X → Finset X → Prop

@[expose] def Supported {X : Type} (R : Constraints X) (p : Finset X) : Prop :=
  ∃ q, R p q ∨ R q p

@[expose] def Valid {X : Type} (R : Constraints X) : Prop :=
  Nonempty X ∧ ∀ p, Supported R p → (p.card = 1 ∨ p.card = 2)

@[expose] def Common {X : Type} {m : ℕ} (M : Model X m) (p : Finset X) (v : Fin m) : Prop :=
  ∀ x ∈ p, M.below (M.leaf x) v

@[expose] def Least {X : Type} {m : ℕ} (M : Model X m) (p : Finset X) (v : Fin m) : Prop :=
  Common M p v ∧ ∀ w, Common M p w → M.below v w

@[expose] def Realizes {X : Type} {m : ℕ} (M : Model X m) (R : Constraints X) : Prop :=
  (∀ p, Supported R p ∨ p.card = 1 → ∃ v, Least M p v) ∧
  ∀ p q, R p q → ∀ u v, Least M p u → Least M q v →
    (Relation.TransGen R q p → u = v) ∧ (¬ Relation.TransGen R q p → M.below u v ∧ u ≠ v)

inductive Kind where | dag | network | tree deriving DecidableEq

@[expose] def Rooted {X : Type} {m : ℕ} (M : Model X m) : Prop := ∃ r, ∀ u, M.below u r

@[expose] def HasKind {X : Type} {m : ℕ} (M : Model X m) : Kind → Prop
  | .dag => True
  | .network => Rooted M
  | .tree => Rooted M ∧ ∀ v i j, M.below v i → M.below v j → M.below i j ∨ M.below j i

@[expose] def Budget {X : Type} (R : Constraints X) (k : Kind) (b : ℕ) : Prop :=
  ∃ m ≤ b, ∃ M : Model X m, HasKind M k ∧ Realizes M R

@[expose] def Minimum {X : Type} (R : Constraints X) (k : Kind) (b : ℕ) : Prop :=
  Budget R k b ∧ ∀ t, Budget R k t → b ≤ t

@[expose] noncomputable def pairCount {X : Type} [Fintype X] [DecidableEq X] (R : Constraints X) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Finset X => p.card = 2 ∧ Supported R p)).card

@[expose] def NoIsolates {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  0 < n ∧ ∀ i, ∃ j, H.Adj i j

@[expose] def Colorable {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → Fin k, ∀ i j, H.Adj i j → c i ≠ c j

@[expose] def Chromatic {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  Colorable H k ∧ ∀ t, Colorable H t → k ≤ t

@[expose] def privatePair {n : ℕ} (i : Fin n) : Finset (Fin n × Bool) :=
  {(i, false), (i, true)}

@[expose] def edgePair {n : ℕ} (i j : Fin n) : Finset (Fin n × Bool) :=
  {(i, false), (j, false)}

@[expose] def graphRelation {n : ℕ} (H : SimpleGraph (Fin n)) : Constraints (Fin n × Bool) :=
  fun p q => ∃ i j, H.Adj i j ∧ p = privatePair i ∧ q = edgePair i j

/-- A partition is encoded by the fibers of f on supported nonsingleton pairs. -/
structure Names (X : Type) [DecidableEq X] (m : ℕ) where
  leaf : X ↪ Fin m
  f : Finset X → Fin m
  root : Option (Fin m)

@[expose] def Admissible {X : Type} [DecidableEq X] {m : ℕ} (A : Names X m) (R : Constraints X) : Prop :=
  (∀ x, A.f {x} = A.leaf x) ∧
  (∀ p, p.card = 2 → Supported R p → ∀ x, A.f p ≠ A.leaf x) ∧
  ∀ u, (∃ x, A.leaf x = u) ∨ (∃ p, p.card = 2 ∧ Supported R p ∧ A.f p = u) ∨
    A.root = some u

/-- Initial facts and closure rules for a guessed set of LCA names. -/
@[expose] def ClosedFor {X : Type} [DecidableEq X] {m : ℕ} (R : Constraints X) (A : Names X m)
    (D : Fin m → Fin m → Prop) : Prop :=
  (∀ u, D u u) ∧ (∀ u v w, D u v → D v w → D u w) ∧
  (∀ p, p.card = 2 → Supported R p → ∀ x ∈ p, D (A.leaf x) (A.f p)) ∧
  (∀ p q, R p q → D (A.f p) (A.f q)) ∧
  (∀ r, A.root = some r → ∀ u, D u r) ∧
  ∀ p, p.card = 2 → Supported R p → ∀ z, (∀ x ∈ p, D (A.leaf x) z) → D (A.f p) z

@[expose] def Forced {X : Type} [DecidableEq X] {m : ℕ} (R : Constraints X) (A : Names X m)
    (u v : Fin m) : Prop := ∀ D, ClosedFor R A D → D u v

@[expose] def Accepts {X : Type} [DecidableEq X] {m : ℕ} (R : Constraints X) (A : Names X m) : Prop :=
  (∀ p q, R p q → (Relation.TransGen R q p ↔ A.f p = A.f q)) ∧
  (∀ u v, Forced R A u v → Forced R A v u → u = v) ∧
  ∀ x u, Forced R A u (A.leaf x) → u = A.leaf x

@[expose] def FixedWitness {X : Type} [DecidableEq X] {m : ℕ} (R : Constraints X) (A : Names X m) : Prop :=
  ∃ M : Model X m, M.leaf = A.leaf ∧ Realizes M R ∧
    (∀ p, Supported R p → Least M p (A.f p)) ∧ ∀ r, A.root = some r → ∀ u, M.below u r

end MinimumRealization
