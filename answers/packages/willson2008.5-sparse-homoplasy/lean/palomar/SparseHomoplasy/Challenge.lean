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

namespace SparseHomoplasyChallenge
open SparseHomoplasy Finset Relation

theorem clock_structure {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (fork : ∀ v ∉ N.samples, 2 ≤ (normalChildren N v).card) :
    Acyclic N ∧ HasNormalWitnesses N ∧
    (∀ v, ∃ tail, Path N N.root tail ∧ endpoint N.root tail = v) ∧
    (∀ a b z, (a, b) ∈ N.arcs →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) a z →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) z b → a = z ∨ z = b) := by
  sorry

theorem literal_walk {m n : ℕ} (N : Network m n) (h : Fin n)
    (hh : 2 ≤ (parents N h).card) :
    ∃ x : Fin 4 → Fin n, x 1 = x 3 ∧ ∀ i,
      (x i, x (i+1)) ∈ N.arcs ∨
      (2 ≤ (parents N (x i)).card ∧ x (i-1) ≠ x (i+1) ∧
        (x (i-1), x i) ∈ N.arcs ∧ (x (i+1), x i) ∈ N.arcs) := by
  sorry

theorem reverse_repeats {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (d : ℕ) (hd : 0 < d) (x : ℕ → Fin n)
    (period : ∀ i, x (i + d) = x i)
    (walk : ∀ i, (x (i+1), x (i+2)) ∈ N.arcs ∨
      (2 ≤ (parents N (x (i+1))).card ∧ x i ≠ x (i+2) ∧
        (x i, x (i+1)) ∈ N.arcs ∧ (x (i+2), x (i+1)) ∈ N.arcs)) :
    3 ≤ d ∧ ∃ i, x i = x (i + 2) ∧ 2 ≤ (parents N (x i)).card := by
  sorry

theorem clean_ambiguity :
    ∃ (N M : Network 13 15) (t r : Fin 15 → ℕ) (H J : History 15 12),
      Clock N t ∧ Clock M r ∧
      (∀ v ∉ N.samples, 2 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 2 ≤ (normalChildren M v).card) ∧
      SampledSiblings N ∧ SampledSiblings M ∧
      (∀ i, Clean N H i ∧ Clean M J i ∧ Observation N H i = Observation M J i) ∧
      Witnesses N H univ 1 ∧ Witnesses M J univ 1 ∧
      ¬ (∃ f : Fin 15 ≃ Fin 15, ArcIso N M f) := by
  sorry

theorem clean_pattern {m n : ℕ} (N : Network m n)
    (ac : Acyclic N) (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (short : ∀ a b d, (a, b) ∈ N.arcs →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) a d →
      ReflTransGen (fun i j => (i, j) ∈ N.arcs) d b → a = d ∨ d = b)
    (hn : HasNormalWitnesses N)
    (fork : ∀ x ∉ N.samples, ∃ a ∈ normalChildren N x, ∃ b, (x, b) ∈ N.arcs ∧ a ≠ b) :
    CleanPatternDetermines N := by
  sorry

theorem clean_sparse {m n s : ℕ} (N : Network m n) (H : History n s) (i : Fin s)
    (g l : ℕ) (ac : Acyclic N) (src : ∀ x, (parents N x).card = 0 ↔ x = N.root)
    (cl : Clean N H i) : SparseAt N H i g l := by
  sorry

theorem robust_merge {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (v w : Fin n) (a b : Fin s → Bool)
    (hv : v ∈ D.U) (hw : w ∈ D.U) (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, a i = H.bit i v ∧ b i = H.bit i w) :
    ((P.filter fun i => a i ≠ b i).card ≤ e ↔ v = w) := by
  sorry

theorem robust_step {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (K : History n s)
    (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v) :
    (∀ x ∈ D.A, e < (PrivateSites K P D.A x).card →
      Terminal N D.U x ∧ PrivateSites K P D.A x ∩ D.S = OriginSites H D.S x) ∧
    ((∀ x ∈ D.A, (PrivateSites K P D.A x).card ≤ e) →
      ((∃ v ∈ D.U, v ≠ N.root) → ∃ x p q, Test K P D.A x p q e) ∧
      (∀ x p q, Test K P D.A x p q e → Terminal N D.U x ∧ parents N x = {p, q})) := by
  sorry

theorem pair_unique {m n s e : ℕ} {N : Network m n} {H : History n s} {t : Fin n → ℕ}
    (D : Stage N H t e) (P : Finset (Fin s)) (K : History n s)
    (sub : D.S ⊆ P) (few : (P \ D.S).card ≤ e)
    (agree : ∀ i ∈ D.S, ∀ v ∈ D.A, K.bit i v = H.bit i v)
    (none : ∀ x ∈ D.A, (PrivateSites K P D.A x).card ≤ e)
    (x p q : Fin n) (test : Test K P D.A x p q e) :
    ∀ y ∈ D.A, y ≠ x → e < (PairSites K P D.A x y).card → y = p ∨ y = q := by
  sorry

theorem size_bound {m n : ℕ} (N : Network m n) (t : Fin n → ℕ)
    (c : Clock N t) (b : Branching N) : n + 1 ≤ 2 * m := by
  sorry

theorem clean_topology {m n k : ℕ} (N : Network m n) (M : Network m k)
    (t : Fin n → ℕ) (r : Fin k → ℕ) (c : Clock N t) (d : Clock M r)
    (b : Branching N) (b' : Branching M) : CleanIdentifies N M := by
  sorry

theorem retained_witnesses {m n s : ℕ} (N : Network m n) (H : History n s)
    (S T : Finset (Fin s)) (e : ℕ) (w : Witnesses N H S (e + 1))
    (loss : (S \ T).card ≤ e) : Witnesses N H (S ∩ T) 1 := by
  sorry

theorem common_clean_topology {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (S T : Finset (Fin s)) (e : ℕ)
    (source : CleanIdentifies N M)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (fewH : (Finset.univ \ S).card ≤ e) (fewJ : (Finset.univ \ T).card ≤ e)
    (wH : Witnesses N H S (e + 1)) (wJ : Witnesses M J T (e + 1)) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f := by
  sorry

theorem frequent_clean_panel {m n s : ℕ} (N : Network m n) (H : History n s)
    (S R : Finset (Fin s)) (e : ℕ) (source : CleanPatternDetermines N)
    (clean : ∀ i ∈ S, Clean N H i) (few : (Finset.univ \ S).card ≤ e)
    (cover : ∀ i, Large (Observation N H) e i ↔
      ∃ j ∈ R, Observation N H i = Observation N H j)
    (w : Witnesses N H (LargeSites S (Observation N H) e) 1) :
    ∃ J : History n s, (∀ i ∈ R, Clean N J i ∧ Observation N H i = Observation N J i) ∧
      Witnesses N J R 1 := by
  sorry

theorem native_frequent {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (t : Fin n → ℕ) (r : Fin k → ℕ)
    (S T R : Finset (Fin s)) (e : ℕ) (c : Clock N t) (d : Clock M r)
    (bn : Branching N) (bm : Branching M)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (fewH : (univ \ S).card ≤ e) (fewJ : (univ \ T).card ≤ e)
    (cover : ∀ i, Large (Observation N H) e i ↔
      ∃ j ∈ R, Observation N H i = Observation N H j)
    (wH : Witnesses N H (LargeSites S (Observation N H) e) 1)
    (wJ : Witnesses M J (LargeSites T (Observation M J) e) 1) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f := by
  sorry

theorem normal_child_fan {m n : ℕ} (N : Network m n) (v : Fin n)
    (acyclic : Acyclic N) (normal : HasNormalWitnesses N) :
    ∃ paths : ↥(normalChildren N v) → List (Fin n), Fan N v paths := by
  sorry

theorem certified_states {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (sparse : SparseAt N H i g l) :
    (g + 1 < endpointOnes N H i v p → H.bit i v = true) ∧
    (l < (normalChildren N v).card - endpointOnes N H i v p → H.bit i v = false) := by
  sorry

theorem full_fan_recovery {m n s : ℕ} (N : Network m n) (H : History n s)
    (i : Fin s) (v : Fin n) (g l : ℕ)
    (p : ↥(normalChildren N v) → List (Fin n)) (fan : Fan N v p)
    (enough : g + l + 2 ≤ (normalChildren N v).card)
    (sparse : SparseAt N H i g l) :
    (H.bit i v = true ↔ g + 1 < endpointOnes N H i v p) := by
  sorry

theorem same_realized {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (g l : ℕ) (f : Fin n ≃ Fin k)
    (iso : ArcIso N M f) (ac : Acyclic N) (hw : HasNormalWitnesses N)
    (degree : ∀ v ∉ N.samples, g + l + 2 ≤ (normalChildren N v).card)
    (same : ∀ i, Observation N H i = Observation M J i)
    (sp : ∀ i, SparseAt N H i g l) (sp' : ∀ i, SparseAt M J i g l) :
    ∀ i v, H.bit i v = J.bit i (f v) := by
  sorry

theorem native_recovery {m n k s : ℕ} (N : Network m n) (M : Network m k)
    (H : History n s) (J : History k s) (t : Fin n → ℕ) (r : Fin k → ℕ)
    (S T : Finset (Fin s)) (e g l : ℕ) (pos : 1 ≤ g + l)
    (c : Clock N t) (d : Clock M r)
    (deg : ∀ v ∉ N.samples, g + l + 2 ≤ (normalChildren N v).card)
    (deg' : ∀ v ∉ M.samples, g + l + 2 ≤ (normalChildren M v).card)
    (same : ∀ i, Observation N H i = Observation M J i)
    (cleanH : ∀ i ∈ S, Clean N H i) (cleanJ : ∀ i ∈ T, Clean M J i)
    (excH : ∀ i ∉ S, SparseAt N H i g l) (excJ : ∀ i ∉ T, SparseAt M J i g l)
    (fewH : (univ \ S).card ≤ e) (fewJ : (univ \ T).card ≤ e)
    (wH : Witnesses N H S (e + 1)) (wJ : Witnesses M J T (e + 1)) :
    ∃ f : Fin n ≃ Fin k, ArcIso N M f ∧ ∀ i v, H.bit i v = J.bit i (f v) := by
  sorry

theorem tree_ambiguity (e : ℕ) (positive : 1 ≤ e) :
    ∃ N M : Network 6 7, (∃ t r, Clock N t ∧ Clock M r) ∧ ¬ (∃ f : Fin 7 ≃ Fin 7, ArcIso N M f) ∧
      (∀ v ∉ N.samples, 4 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 4 ≤ (normalChildren M v).card) ∧
      ∃ (s : ℕ) (H J : History 7 s) (S T : Finset (Fin s)),
        s = 7 * e ∧ 0 < s ∧
        (∀ i, Observation N H i = Observation M J i) ∧
        (∀ i ∈ S, Clean N H i) ∧ (∀ i ∈ T, Clean M J i) ∧
        (∀ i, SparseAt N H i 1 1 ∧ SparseAt M J i 1 1) ∧
        (Finset.univ \ S).card = e ∧ (Finset.univ \ T).card = e ∧
        Witnesses N H S e ∧ Witnesses M J T e := by
  sorry

theorem sharp_witness_topology (e : ℕ) (positive : 1 ≤ e) :
    ∃ N M : Network 6 7, ¬ (∃ f : Fin 7 ≃ Fin 7, ArcIso N M f) ∧
      (∀ v ∉ N.samples, 4 ≤ (normalChildren N v).card) ∧
      (∀ v ∉ M.samples, 4 ≤ (normalChildren M v).card) ∧
      ∃ (s : ℕ) (H J : History 7 s) (S T : Finset (Fin s)),
        (∀ i, Observation N H i = Observation M J i) ∧
        (∀ i ∈ S, Clean N H i) ∧ (∀ i ∈ T, Clean M J i) ∧
        (∀ i, SparseAt N H i 1 1 ∧ SparseAt M J i 1 1) ∧
        (Finset.univ \ S).card = e ∧ (Finset.univ \ T).card = e ∧
        Witnesses N H S e ∧ Witnesses M J T e := by
  sorry

theorem sharp_alignment {g l : ℕ} (pos : 1 ≤ g + l) (k : ℕ) :
    ∃ (N : Network (g + l + 2) (g + l + 3)) (v : Fin (g + l + 3)) (t : Fin (g + l + 3) → ℕ),
      Clock N t ∧ Branching N ∧ v ∉ N.samples ∧ (normalChildren N v).card = g + l + 1 ∧
      N.arcs = insert (N.root, v) ((N.samples.erase N.root).image (fun a => (v, a))) ∧
      ∃ (s : ℕ) (H J : History (g + l + 3) (s + 1)),
        (∀ i, Observation N H i = Observation N J i) ∧
        (∀ i ∈ univ.erase 0, Clean N H i ∧ Clean N J i ∧ H.bit i = J.bit i) ∧
        Witnesses N H (univ.erase 0) k ∧ Witnesses N J (univ.erase 0) k ∧
        SparseAt N H 0 g l ∧ SparseAt N J 0 g l ∧ H.bit 0 v = false ∧ J.bit 0 v = true := by
  sorry

theorem sharp_fan {g l : ℕ} (pos : 1 ≤ g + l) :
    ∃ N : Network (g + l + 2) (g + l + 3), ∃ v : Fin (g + l + 3),
      v ∉ N.samples ∧ (normalChildren N v).card = g + l + 1 ∧
      N.arcs = insert (N.root, v)
        ((N.samples.erase N.root).image (fun a => (v, a))) ∧
      ∃ H J : History (g + l + 3) 1,
        SparseAt N H 0 g l ∧ SparseAt N J 0 g l ∧ Observation N H 0 = Observation N J 0 ∧
        H.bit 0 v = false ∧ J.bit 0 v = true := by
  sorry

end SparseHomoplasyChallenge
