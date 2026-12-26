module

public import BlobReconstruction.PathDefs

@[expose] public noncomputable section

namespace BlobReconstruction

/-- A cycle has a terminal label at its unique sink. Adjacent cycles meet.
A parallel pair is represented by the labels on its two edge sides. -/
structure CycleData {X : Type*} [DecidableEq X]
    (U : Finset X) (rank : Finset X → ℕ) (J : Type*) where
  terminal : J → X
  valid : ∀ i, terminal i ∈ U
  meet : J → J → Prop
  carries : J → X → Prop
  covered : ∀ a ∈ U, ∃ i, carries i a
  pairs : Finset (Finset X)
  occupied : ∀ B ∈ pairs, B.Nonempty ∧ B ⊆ U
  pinned : Finset X → X → Prop
  loss : ∀ D ⊆ U, ∀ y ∈ D, 3 ≤ (D.erase y).card → pinned D y →
    rank (D.erase y) < rank D
  cycle : ∀ D ⊆ U, 3 ≤ D.card → ∀ i, terminal i ∈ D →
    ∀ a ∈ D, terminal i ≠ a → carries i a → pinned D (terminal i)
  overlap : ∀ D ⊆ U, 3 ≤ D.card → ∀ i j, meet i j → terminal i ∈ D →
    terminal j ∈ D → terminal i ≠ terminal j → pinned D (terminal j)
  parallel : ∀ D ⊆ U, 3 ≤ D.card → (∀ i, terminal i ∈ D) →
    ∀ B ∈ pairs, ∀ y, D ∩ B = {y} → pinned D y
  full : ∀ A ⊆ U, 3 ≤ A.card → (∀ i, terminal i ∈ A) →
    (∀ B ∈ pairs, (A ∩ B).Nonempty) → rank A = rank U
  bounded : ∀ A ⊆ U, rank A ≤ rank U

/-- Connectivity propagates the single-cycle condition between terminals. -/
structure Exposure {X : Type*} [DecidableEq X]
    (U : Finset X) (rank : Finset X → ℕ) (J : Type*) extends CycleData U rank J where
  connected : ∀ i j, Relation.ReflTransGen meet i j

/-- A greedy augmentation round chooses any improving label or stays put. -/
def advance {X : Type*} [DecidableEq X] (U : Finset X)
    (rank : Finset X → ℕ) (A : Finset X) : Finset X := by
  classical
  exact if h : ∃ y ∈ U, rank A < rank (insert y A) then insert h.choose A else A

/-- A scan of the whole label set per round. -/
def greedy {X : Type*} [DecidableEq X] (U : Finset X) (rank : Finset X → ℕ)
    (A : Finset X) : ℕ → Finset X
  | 0 => A
  | k + 1 => advance U rank (greedy U rank A k)

/-- New tokens carry a budget of k promotions. Old tokens of swallowed
pieces spend at least one unit of their remaining budget. -/
def reserve (k : ℕ) (B : ℕ × ℕ) : ℕ := (B.1 - 2) * (k - B.2)

def mass (B : ℕ × ℕ) : ℕ := B.1 - 2

/-- A local update consumes fragments (degree, rank), retaining the rest. -/
inductive Updates (k : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Prop where
  | finish (parts) : Updates k parts 0 0
  | reorder (before after : List (ℕ × ℕ)) (m n : ℕ)
      (order : before.Perm after) (next : Updates k after m n) : Updates k before m n
  | extend (old rest : List (ℕ × ℕ)) (new : ℕ × ℕ) (m n : ℕ)
      (positive : 3 ≤ new.1)
      (join : mass new = (old.map mass).sum + 1)
      (same : old = [((new.1 - 1), new.2)] ∨ ∀ b ∈ old, b.2 < new.2)
      (bound : new.2 ≤ k)
      (next : Updates k (new :: rest) m n) :
      Updates k (old ++ rest) (m+1)
        (n + (if old = [((new.1 - 1), new.2)] then 0 else new.1))

/-- A search on the current tree of blobs or in one simple piece. -/
structure SearchSite (n : ℕ) where
  V : Type
  C : Type
  Q : Type
  O : Type
  I : Type
  vertices : Fintype V
  tree : SimpleGraph V
  valid : tree.IsTree
  place : C → V
  side : V → C → I
  key : V → C → ℕ
  live : Finset C
  nonempty : live.Nonempty
  size : live.card ≤ 12*n
  allows : C → Q → O → Prop
  probe : ∀ A ⊆ live, 1 < A.card → ∀ v (cut : I → ℕ),
    ∃ q, ∀ o, let F : Set C := {c | c ∈ A ∧ allows c q o}
      F.Subsingleton ∨
      (∃ w, tree.Adj v w ∧ ∀ c ∈ F, tree.dist (place c) w < tree.dist (place c) v) ∨
      (∃ i, (∀ c ∈ F, side v c = i ∧ key v c < cut i) ∨
        (∀ c ∈ F, side v c = i ∧ cut i < key v c))

def SearchSite.succeeds {n : ℕ} (p : SearchSite n) (t : Strategy p.C p.Q p.O) : Prop :=
  t.within (Nat.clog 2 p.live.card) ∧
    ∀ c ∈ p.live, ∀ oracle : p.Q → p.O, (∀ q, p.allows c q (oracle q)) → t.output oracle = c

/-- A rank search in a nontrivial replacement piece. -/
structure SeedTask (k : ℕ) where
  labels : Finset ℕ
  triple : Finset ℕ
  sub : triple ⊆ labels
  three : triple.card = 3
  rank : Finset ℕ → ℕ
  cycles : Type
  exposure : Exposure labels rank cycles
  level : rank labels ≤ k

end BlobReconstruction
