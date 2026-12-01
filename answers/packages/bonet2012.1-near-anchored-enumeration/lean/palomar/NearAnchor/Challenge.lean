module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace NearAnchor
open Finset

inductive Tree where
  | leaf (x : ℕ)
  | fork (left right : Tree)
deriving DecidableEq, Repr

namespace Tree

def leaves : Tree → Finset ℕ
  | .leaf x => {x}
  | .fork l r => l.leaves ∪ r.leaves

def leafCount : Tree → ℕ
  | .leaf _ => 1
  | .fork l r => l.leafCount + r.leafCount

def Legal : Tree → Prop
  | .leaf _ => True
  | .fork l r => l.Legal ∧ r.Legal ∧ Disjoint l.leaves r.leaves

def clusters : Tree → Finset (Finset ℕ)
  | .leaf x => {{x}}
  | .fork l r => insert (l.leaves ∪ r.leaves) (l.clusters ∪ r.clusters)

def first : Tree → ℕ
  | .leaf x => x
  | .fork l r => min l.first r.first

def Canonical : Tree → Prop
  | .leaf _ => True
  | .fork l r => l.Canonical ∧ r.Canonical ∧ l.first < r.first

def prune (x : ℕ) : Tree → Option Tree
  | .leaf a => if a = x then none else some (.leaf a)
  | .fork l r =>
    match l.prune x, r.prune x with
    | none, t => t
    | t, none => t
    | some a, some b => some (.fork a b)

/-- Incoming vertex edges include the edge above the root. New labels are
inserted in increasing order, so the displayed child order is canonical. -/
def insertions (x : ℕ) : Tree → List Tree
  | .leaf a => [.fork (.leaf a) (.leaf x)]
  | .fork l r =>
    [.fork (.fork l r) (.leaf x)] ++
    (l.insertions x).map (fun u => .fork u r) ++
    (r.insertions x).map (fun v => .fork l v)

end Tree

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq, Repr

structure Quartet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

/-- A hierarchy is laminar; its members are literal descendant-leaf sets. -/
def Laminar (H : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Trip (H : Finset (Finset ℕ)) (r : Triple) : Prop :=
  ∃ C ∈ H, r.a ∈ C ∧ r.b ∈ C ∧ r.c ∉ C

def PairCut (H : Finset (Finset ℕ)) (a b c d : ℕ) : Prop :=
  ∃ C ∈ H, a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C

def Quart (H : Finset (Finset ℕ)) (q : Quartet) : Prop :=
  PairCut H q.a q.b q.c q.d ∨ PairCut H q.c q.d q.a q.b

def Tree.displaysTriple (t : Tree) (r : Triple) : Prop := Trip t.clusters r

def Tree.displaysQuartet (t : Tree) (q : Quartet) : Prop := Quart t.clusters q

def Tree.on (t : Tree) (X : Finset ℕ) : Prop :=
  t.Legal ∧ t.Canonical ∧ t.leaves = X

def Triple.Proper (r : Triple) (X : Finset ℕ) : Prop :=
  r.a ∈ X ∧ r.b ∈ X ∧ r.c ∈ X ∧ [r.a,r.b,r.c].Nodup

def Quartet.Proper (q : Quartet) (X : Finset ℕ) : Prop :=
  q.a ∈ X ∧ q.b ∈ X ∧ q.c ∈ X ∧ q.d ∈ X ∧ [q.a,q.b,q.c,q.d].Nodup

/-- Literal complete rooted-triple encoding of a binary prefix. -/
noncomputable def treeTriples (t : Tree) : Finset Triple := by
  classical
  exact (t.leaves.biUnion (fun a => t.leaves.biUnion (fun b =>
    t.leaves.image (fun c => Triple.mk a b c)))).filter
    (fun r => r.Proper t.leaves ∧ t.displaysTriple r)

/-- All anchored quartet requests have already been converted into `R`.
The exceptional requests `E` omit the anchor and are kept as quartets. -/
def Satisfies {k : ℕ} (R : Finset Triple) (E : Fin k → Quartet) (t : Tree) : Prop :=
  (∀ r ∈ R, t.displaysTriple r) ∧ ∀ i, t.displaysQuartet (E i)

/-- One binary branch replaces each exceptional quartet by two triples. -/
def Branch {k : ℕ} (R : Finset Triple) (E : Fin k → Quartet)
    (choice : Fin k → Bool) : Finset Triple :=
  R ∪ Finset.univ.biUnion (fun i =>
    let q := E i
    if choice i then {⟨q.c,q.d,q.a⟩, ⟨q.c,q.d,q.b⟩}
    else {⟨q.a,q.b,q.c⟩, ⟨q.a,q.b,q.d⟩})

def RootFeasible (X : Finset ℕ) (R : Finset Triple) : Prop :=
  ∃ t : Tree, t.on X ∧ ∀ r ∈ R, t.displaysTriple r

def MixedFeasible {k : ℕ} (X : Finset ℕ) (R : Finset Triple)
    (E : Fin k → Quartet) : Prop :=
  ∃ t : Tree, t.on X ∧ Satisfies R E t

/-- Published BUILD correctness is used only through this explicit interface.
No oracle correctness assertion is introduced as an axiom. -/
def CorrectRootOracle (oracle : Finset Triple → Bool) (X : Finset ℕ) : Prop :=
  ∀ R, (∀ r ∈ R, r.Proper X) → (oracle R = true ↔ RootFeasible X R)

def branchOracle {k : ℕ} (oracle : Finset Triple → Bool)
    (R : Finset Triple) (E : Fin k → Quartet) : Bool :=
  decide (∃ choice : Fin k → Bool, oracle (Branch R E choice) = true)

/-- Literal unpruned leaf-insertion search space. -/
def extensions : List ℕ → Tree → List Tree
  | [], t => [t]
  | x :: xs, t => (t.insertions x).flatMap (extensions xs)

/-- Remove a sequence in reverse insertion order. -/
def pruneMany : List ℕ → Tree → Option Tree
  | [], t => some t
  | x :: xs, t => (pruneMany xs t).bind (Tree.prune x)

/-- Depth-first enumeration with a completion-feasibility predicate. -/
def enumerate (oracle : List ℕ → Tree → Bool) : List ℕ → Tree → List Tree
  | [], t => if oracle [] t then [t] else []
  | x :: xs, t =>
    if oracle (x :: xs) t then (t.insertions x).flatMap (enumerate oracle xs) else []

def CompletionOracle (oracle : List ℕ → Tree → Bool) (P : Tree → Prop) : Prop :=
  ∀ xs t, oracle xs t = true ↔ ∃ v ∈ extensions xs t, P v

/-- All pending labels are strictly increasing and greater than current
labels; together they are exactly the target taxa. -/
def Admissible (X : Finset ℕ) (xs : List ℕ) (t : Tree) : Prop :=
  t.Legal ∧ t.Canonical ∧ xs.Nodup ∧ xs.Pairwise (· < ·) ∧
  (∀ x ∈ xs, ∀ a ∈ t.leaves, a < x) ∧ X = t.leaves ∪ xs.toFinset

/-- Standard rooted-tree restriction/identification interface. It concerns
actual canonical binary trees, their full triple sets, and literal insertions. -/
def RootedPrefixProperty : Prop :=
  ∀ X xs t, Admissible X xs t → ∀ u, u.on X →
    ((∀ r ∈ treeTriples t, u.displaysTriple r) ↔ u ∈ extensions xs t)

noncomputable def prefixOracle {k : ℕ} (oracle : Finset Triple → Bool)
    (R : Finset Triple) (E : Fin k → Quartet) (_xs : List ℕ) (t : Tree) : Bool :=
  branchOracle oracle (R ∪ treeTriples t) E

end NearAnchor
-- END SHARED DEFINITIONS

namespace NearAnchorChallenge
open NearAnchor
attribute [local instance] Classical.propDecidable

/-- Lemma 1, paired-cluster equivalence. Intentional challenge target. -/
theorem pairCut_iff_two_triples (H : Finset (Finset ℕ)) (lam : Laminar H)
    (a b c d : ℕ) :
    PairCut H a b c d ↔ Trip H ⟨a,b,c⟩ ∧ Trip H ⟨a,b,d⟩ := by
  sorry

/-- Lemma 1, exceptional quartet. Intentional challenge target. -/
theorem quartet_iff_two_branches (t : Tree) (ht : t.Legal) (q : Quartet) :
    t.displaysQuartet q ↔
      (t.displaysTriple ⟨q.a,q.b,q.c⟩ ∧ t.displaysTriple ⟨q.a,q.b,q.d⟩) ∨
      (t.displaysTriple ⟨q.c,q.d,q.a⟩ ∧ t.displaysTriple ⟨q.c,q.d,q.b⟩) := by
  sorry

/-- Lemma 1, anchor conversion. Intentional challenge target. -/
theorem anchor_reduction (t : Tree) (anchor a b c : ℕ)
    (fresh : anchor ∉ t.leaves) (ha : a ∈ t.leaves) (hc : c ∈ t.leaves) :
    (Tree.fork (.leaf anchor) t).displaysQuartet ⟨a,b,c,anchor⟩ ↔
      t.displaysTriple ⟨a,b,c⟩ := by
  sorry

/-- Theorem 2, feasibility equivalence. Intentional challenge target. -/
theorem feasible_iff_branch {k : ℕ} (X : Finset ℕ) (R : Finset Triple)
    (E : Fin k → Quartet) :
    MixedFeasible X R E ↔ ∃ choice : Fin k → Bool, RootFeasible X (Branch R E choice) := by
  sorry

/-- Theorem 2, proper-triple oracle composition. Intentional challenge target. -/
theorem branch_oracle_correct {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (correct : CorrectRootOracle oracle X)
    (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X) :
    branchOracle oracle R E = true ↔ MixedFeasible X R E := by
  sorry

/-- Theorem 2, branch count. Intentional challenge target. -/
theorem branch_count (k : ℕ) : Fintype.card (Fin k → Bool) = 2^k := by
  sorry

/-- Theorem 2, branch size. Intentional challenge target. -/
theorem branch_size {k : ℕ} (R : Finset Triple) (E : Fin k → Quartet)
    (choice : Fin k → Bool) : (Branch R E choice).card ≤ R.card + 2*k := by
  sorry

/-- Lemma 3, number of insertion sites. Intentional challenge target. -/
theorem insertion_count (t : Tree) (x : ℕ) :
    (t.insertions x).length = 2*t.leafCount-1 := by
  sorry

/-- Lemma 3, literal deletion inverse. Intentional challenge target. -/
theorem prune_inserted (t : Tree) (x : ℕ) (hx : x ∉ t.leaves)
    {u : Tree} (hu : u ∈ t.insertions x) : u.prune x = some t := by
  sorry

/-- Lemma 3, distinct insertions. Intentional challenge target. -/
theorem insertions_nodup (t : Tree) (x : ℕ) (hx : x ∉ t.leaves) :
    (t.insertions x).Nodup := by
  sorry

/-- Lemma 3, disjoint parent families. Intentional challenge target. -/
theorem insertion_parent_unique (s t : Tree) (x : ℕ)
    (hs : x ∉ s.leaves) (ht : x ∉ t.leaves) {u : Tree}
    (hu : u ∈ s.insertions x) (hv : u ∈ t.insertions x) : s = t := by
  sorry

/-- Lemma 3, canonical representation. Intentional challenge target. -/
theorem inserted_canonical (t : Tree) (ht : t.Canonical) (x : ℕ)
    (hx : ∀ a ∈ t.leaves, a < x) {u : Tree} (hu : u ∈ t.insertions x) : u.Canonical := by
  sorry

/-- Theorem 4, unique insertion histories. Intentional challenge target. -/
theorem extensions_nodup (xs : List ℕ) (nodup : xs.Nodup) (t : Tree)
    (fresh : ∀ x ∈ xs, x ∉ t.leaves) : (extensions xs t).Nodup := by
  sorry

/-- Theorem 4, actual completion query. Intentional challenge target. -/
theorem prefix_oracle_correct {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (t : Tree) (h : Admissible X xs t) :
    prefixOracle oracle R E xs t = true ↔
      ∃ u ∈ extensions xs t, u.on X ∧ Satisfies R E u := by
  sorry

/-- Theorem 4, exact filtered enumeration. Intentional challenge target. -/
theorem enumerate_exact {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (t : Tree) (h : Admissible X xs t) :
    enumerate (prefixOracle oracle R E) xs t =
      (extensions xs t).filter (fun u => decide (Satisfies R E u)) := by
  sorry

/-- Theorem 4, every actual tree exactly once. Intentional challenge target. -/
theorem all_solutions {k : ℕ} (oracle : Finset Triple → Bool)
    (X : Finset ℕ) (buildCorrect : CorrectRootOracle oracle X)
    (prefixProperty : RootedPrefixProperty) (R : Finset Triple) (E : Fin k → Quartet)
    (hr : ∀ r ∈ R, r.Proper X) (hq : ∀ i, (E i).Proper X)
    (xs : List ℕ) (a : ℕ) (h : Admissible X xs (.leaf a)) :
    (enumerate (prefixOracle oracle R E) xs (.leaf a)).Nodup ∧
    ∀ u, u ∈ enumerate (prefixOracle oracle R E) xs (.leaf a) ↔
      u.on X ∧ Satisfies R E u := by
  sorry

/-- Corollary 5, uniqueness. Intentional challenge target. -/
theorem two_output_classification (L : List Tree) :
    (L.take 2).length = min 2 L.length ∧
    ((L.take 2).length = 0 ↔ L = []) ∧
    ((L.take 2).length = 1 ↔ L.length = 1) ∧
    ((L.take 2).length = 2 ↔ 2 ≤ L.length) := by
  sorry

/-- Corollary 5, supplied solutions. Intentional challenge target. -/
theorem another_solution_prefix (L : List Tree) (hn : L.Nodup) (B : Finset Tree) :
    (∃ t ∈ L, t ∉ B) ↔ ∃ t ∈ L.take (B.card+1), t ∉ B := by
  sorry

/-- Section 4, scalar delay accounting only. Intentional challenge target. -/
theorem delay_arithmetic (n k B overhead : ℕ) (nodeCalls : ℕ)
    (hcalls : nodeCalls ≤ 4*n*n) (hlocal : overhead ≤ 2^k*B) :
    nodeCalls*(2^k*B+overhead) ≤ 8*n*n*2^k*B := by
  sorry

end NearAnchorChallenge
