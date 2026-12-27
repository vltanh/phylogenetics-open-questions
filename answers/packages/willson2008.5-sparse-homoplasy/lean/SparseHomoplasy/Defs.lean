module

public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

namespace SparseHomoplasy

structure Network (m n : ℕ) where
  arcs : Finset (Fin n × Fin n)
  name : Fin m ↪ Fin n
  rootName : Fin m

def Network.root {m n : ℕ} (N : Network m n) := N.name N.rootName

def Network.samples {m n : ℕ} (N : Network m n) : Finset (Fin n) :=
  Finset.univ.image N.name

def parents {m n : ℕ} (N : Network m n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => (u, v) ∈ N.arcs)

def normalChildren {m n : ℕ} (N : Network m n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (u, v) ∈ N.arcs ∧ (parents N v).card = 1)

def Path {m n : ℕ} (N : Network m n) (u : Fin n) : List (Fin n) → Prop
  | [] => True
  | v :: tail => (u, v) ∈ N.arcs ∧ Path N v tail

def NormalPath {m n : ℕ} (N : Network m n) (u : Fin n) (tail : List (Fin n)) : Prop :=
  Path N u tail ∧ ∀ v ∈ tail, (parents N v).card = 1

def endpoint {n : ℕ} (u : Fin n) (tail : List (Fin n)) :=
  (u :: tail).getLast (List.cons_ne_nil _ _)

def pathArcs {n : ℕ} (u : Fin n) : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | v :: tail => (u, v) :: pathArcs v tail

def Acyclic {m n : ℕ} (N : Network m n) : Prop :=
  ∀ u tail, tail ≠ [] → Path N u tail → endpoint u tail ≠ u

def HasNormalWitnesses {m n : ℕ} (N : Network m n) : Prop :=
  ∀ u, ∃ tail, NormalPath N u tail ∧ endpoint u tail ∈ N.samples

structure History (n s : ℕ) where
  bit : Fin s → Fin n → Bool
  origin : Fin s → Option (Fin n)

def Clean {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s) : Prop :=
  H.bit i N.root = false ∧
  (∀ v, H.origin i = some v → H.bit i v = true) ∧
  (∀ p v, (p, v) ∈ N.arcs → (parents N v).card = 1 →
    (H.bit i v = true ↔ H.bit i p = true ∨ H.origin i = some v)) ∧
  (∀ v, 2 ≤ (parents N v).card →
    (H.bit i v = true → H.origin i = some v ∨ ∃ p ∈ parents N v, H.bit i p = true) ∧
    (∀ p ∈ parents N v, H.origin i = some p → H.bit i v = true))

def AuditGains {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s) :
    Finset (Fin n × Fin n) :=
  N.arcs.filter fun e => (parents N e.2).card = 1 ∧
    H.bit i e.1 = false ∧ H.bit i e.2 = true

def AuditLosses {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s) :
    Finset (Fin n × Fin n) :=
  N.arcs.filter fun e => (parents N e.2).card = 1 ∧
    H.bit i e.1 = true ∧ H.bit i e.2 = false

def SparseAt {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s)
    (g l : ℕ) : Prop :=
  H.bit i N.root = false ∧
  (∀ v, H.origin i = some v → H.bit i v = true ∧
    ((parents N v).card = 1 → ∀ p ∈ parents N v, H.bit i p = false)) ∧
  ((AuditGains N H i).filter fun e => H.origin i ≠ some e.2).card ≤ g ∧
  (AuditLosses N H i).card ≤ l ∧
  (∀ v, 2 ≤ (parents N v).card →
    (H.bit i v = true → H.origin i = some v ∨ ∃ p ∈ parents N v, H.bit i p = true) ∧
    (∀ p ∈ parents N v, H.origin i = some p → H.bit i v = true))

def OriginSites {n s : ℕ} (H : History n s) (S : Finset (Fin s)) (v : Fin n) :
    Finset (Fin s) := S.filter fun i => H.origin i = some v

def ParentalLossSites {n s : ℕ} (H : History n s) (S : Finset (Fin s))
    (p v : Fin n) : Finset (Fin s) :=
  S.filter fun i => H.bit i p = true ∧ H.bit i v = false

def Witnesses {m n s : ℕ} (N : Network m n) (H : History n s)
    (S : Finset (Fin s)) (k : ℕ) : Prop :=
  (∀ v, (parents N v).card = 1 → k ≤ (OriginSites H S v).card) ∧
  (∀ p v, 2 ≤ (parents N v).card → p ∈ parents N v → k ≤ (ParentalLossSites H S p v).card)

def Observation {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s) :
    Fin m → Bool := fun a => H.bit i (N.name a)

noncomputable def Large {m s : ℕ} (observed : Fin s → Fin m → Bool) (e : ℕ) (i : Fin s) :
    Prop := by
  classical
  exact e < (Finset.univ.filter fun j => observed j = observed i).card

noncomputable def LargeSites {m s : ℕ} (S : Finset (Fin s))
    (observed : Fin s → Fin m → Bool) (e : ℕ) : Finset (Fin s) := by
  classical
  exact S.filter (Large observed e)

def ArcIso {m n k : ℕ} (N : Network m n) (M : Network m k) (f : Fin n ≃ Fin k) : Prop :=
  f N.root = M.root ∧ (∀ i, f (N.name i) = M.name i) ∧
  (∀ u v, (u, v) ∈ N.arcs ↔ (f u, f v) ∈ M.arcs)

/-- Uniform identifiability from a single clean witness per required family. -/
def CleanIdentifies {m n k : ℕ} (N : Network m n) (M : Network m k) : Prop :=
  ∀ (s : ℕ) (H : History n s) (J : History k s) (S : Finset (Fin s)),
    (∀ i ∈ S, Clean N H i ∧ Clean M J i ∧ Observation N H i = Observation M J i) →
    Witnesses N H S 1 → Witnesses M J S 1 → ∃ f : Fin n ≃ Fin k, ArcIso N M f

/-- Interface to Willson Theorem 3.1, including unique original mutation locations. -/
def CleanPatternDetermines {m n : ℕ} (N : Network m n) : Prop :=
  ∀ (s : ℕ) (H J : History n s) (i j : Fin s),
    Clean N H i → Clean N J j → Observation N H i = Observation N J j →
    H.bit i = J.bit j ∧ H.origin i = J.origin j

def Fan {m n : ℕ} (N : Network m n) (v : Fin n)
    (paths : ↥(normalChildren N v) → List (Fin n)) : Prop :=
  (∀ c, NormalPath N v (c.val :: paths c) ∧ endpoint c.val (paths c) ∈ N.samples) ∧
  (∀ c d, c ≠ d → List.Disjoint (pathArcs v (c.val :: paths c))
    (pathArcs v (d.val :: paths d)))

def endpointOnes {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s) (v : Fin n)
    (paths : ↥(normalChildren N v) → List (Fin n)) : ℕ :=
  (Finset.univ.filter fun c : ↥(normalChildren N v) =>
    H.bit i (endpoint c.val (paths c)) = true).card

/-- Strict levels with parental ties at a hybrid. -/
structure Clock {m n : ℕ} (N : Network m n) (t : Fin n → ℕ) : Prop where
  source : ∀ x, (parents N x).card = 0 ↔ x = N.root
  rise : ∀ p x, (p, x) ∈ N.arcs → t p < t x
  hybrid : ∀ p x, (p, x) ∈ N.arcs → 2 ≤ (parents N x).card →
    (parents N x).card = 2 ∧ t x = t p + 1 ∧ (parents N p).card = 1 ∧
    ∀ y, (p, y) ∈ N.arcs → 2 ≤ (parents N y).card → y = x

/-- A sampled grandparent needs no extra normal children. -/
def Branching {m n : ℕ} (N : Network m n) : Prop :=
  ∀ a ∉ N.samples, 2 ≤ (normalChildren N a).card ∧
    ∀ p h, (a, p) ∈ N.arcs → (p, h) ∈ N.arcs → 2 ≤ (parents N h).card →
      3 ≤ (normalChildren N a).card

/-- The sampled sibling alternative of Willson (A6b3). -/
def SampledSiblings {m n : ℕ} (N : Network m n) : Prop :=
  ∀ a p h, (a, p) ∈ N.arcs → (p, h) ∈ N.arcs → 2 ≤ (parents N h).card →
    ∃ b ∈ normalChildren N a, b ≠ p ∧ b ∈ N.samples ∧ (normalChildren N b).Nonempty

/-- States of the peeling procedure, with the retained clean columns indexed by S. -/
structure Stage {m n s : ℕ} (N : Network m n) (H : History n s)
    (t : Fin n → ℕ) (e : ℕ) where
  U : Finset (Fin n)
  A : Finset (Fin n)
  S : Finset (Fin s)
  clock : Clock N t
  branch : Branching N
  root : N.root ∈ A
  active : A ⊆ U
  up : ∀ p x, (p, x) ∈ N.arcs → x ∈ U → p ∈ U
  hidden : ∀ x ∈ U, x ∉ A → x ∉ N.samples ∧ ∀ y, (x, y) ∈ N.arcs → y ∈ U
  clean : ∀ i ∈ S, Clean N H i
  markers : ∀ v ∈ U, (parents N v).card = 1 → e < (OriginSites H S v).card
  losses : ∀ p v, v ∈ U → 2 ≤ (parents N v).card → p ∈ parents N v →
    e < (ParentalLossSites H S p v).card

def Terminal {m n : ℕ} (N : Network m n) (U : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ y ∈ U, (x, y) ∉ N.arcs

def PrivateSites {n s : ℕ} (H : History n s) (S : Finset (Fin s))
    (A : Finset (Fin n)) (x : Fin n) : Finset (Fin s) :=
  S.filter fun i => H.bit i x = true ∧ ∀ y ∈ A, H.bit i y = true → y = x

def PairSites {n s : ℕ} (H : History n s) (S : Finset (Fin s))
    (A : Finset (Fin n)) (x p : Fin n) : Finset (Fin s) :=
  S.filter fun i => H.bit i x = true ∧ H.bit i p = true ∧
    ∀ y ∈ A, H.bit i y = true → y = x ∨ y = p

def Signal {n s : ℕ} (H : History n s) (S : Finset (Fin s))
    (A : Finset (Fin n)) (x p : Fin n) (e : ℕ) : Prop :=
  p ∈ A ∧ p ≠ x ∧ e < (PairSites H S A x p).card ∧
    e < (ParentalLossSites H S p x).card

def Test {n s : ℕ} (H : History n s) (S : Finset (Fin s))
    (A : Finset (Fin n)) (x p q : Fin n) (e : ℕ) : Prop :=
  x ∈ A ∧ p ≠ q ∧ Signal H S A x p e ∧ Signal H S A x q e

end SparseHomoplasy
