module

public import Mathlib

@[expose] public section

/-!
Concrete topologically ordered simple DAGs and integer fingerprints.
The graph is constructed by adding vertex n with an explicit finite set of
out-neighbours in Fin n. Marks may occur at leaves or at internal vertices.
Ordinary path-multiplicity vectors mark each leaf by its taxon and nothing else.
-/

namespace MuFingerprint

open scoped BigOperators

universe u

/-- A simple DAG, with edges from newer to older vertices and at most one mark
at a vertex. Repeated marks at different vertices are allowed. -/
inductive Network (α : Type u) : ℕ → Type u
  | empty : Network α 0
  | snoc {n : ℕ} (older : Network α n) (mark : Option α)
      (children : Finset (Fin n)) : Network α (n + 1)

variable {α : Type u}

/-- The concrete type of paths from a vertex to an occurrence of target a.
At a new vertex, a path either stops at its mark or chooses one actual outgoing
edge and continues in the older graph. These constructors distinguish paths,
even when several paths have the same terminal marked vertex. -/
def Path [DecidableEq α] : {n : ℕ} → (N : Network α n) → Fin n → α → Type
  | 0, .empty, i, _ => Fin.elim0 i
  | _ + 1, .snoc N mark children, i, a =>
      Fin.lastCases
        ((if mark = some a then Unit else Empty) ⊕
          (Σ c : {c // c ∈ children}, Path N c.1 a))
        (fun j => Path N j a) i

noncomputable instance pathFintype [DecidableEq α] {n : ℕ}
    (N : Network α n) (i : Fin n) (a : α) : Fintype (Path N i a) := by
  classical
  induction N generalizing i with
  | empty => exact Fin.elim0 i
  | @snoc n N mark children ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change Fintype ((if mark = some a then Unit else Empty) ⊕
          (Σ c : {c // c ∈ children}, Path N c.1 a))
        letI : (c : {c // c ∈ children}) → Fintype (Path N c.1 a) :=
          fun c => ih c.1
        by_cases h : mark = some a <;> simp only [h, if_pos, if_neg] <;> infer_instance
      · simpa only [Path, Fin.lastCases_castSucc] using ih j

/-- Actual numbers of marked paths, defined independently of the scalar DP. -/
noncomputable def pathCount [DecidableEq α] {n : ℕ} (N : Network α n)
    (i : Fin n) (a : α) : ℕ := Fintype.card (Path N i a)

def seed {R : Type*} [Zero R] (mark : Option α) (weight : α → R) : R :=
  match mark with
  | none => 0
  | some a => weight a

/-- The scalar dynamic-programming recurrence. The implementation stores all
older values in an array, so each edge is read once per coordinate. -/
def eval {R : Type*} [AddCommMonoid R] : {n : ℕ} → Network α n →
    (α → R) → Fin n → R
  | 0, .empty, _, i => Fin.elim0 i
  | _ + 1, .snoc N mark children, w, i =>
      Fin.lastCases
        (seed mark w + ∑ c ∈ children, eval N w c)
        (eval N w) i

def edgeCount : {n : ℕ} → Network α n → ℕ
  | 0, .empty => 0
  | _ + 1, .snoc N _ children => edgeCount N + children.card

/-- One token per addition along a real graph edge. -/
def additionTrace : {n : ℕ} → Network α n → List (ℕ × ℕ)
  | 0, .empty => []
  | n + 1, .snoc N _ children =>
      additionTrace N ++ children.toList.map (fun c => (n, c.val))

abbrev Vector (α : Type*) := α → ℕ
abbrev Sample (α : Type*) (Q : ℕ) := α → Fin Q

def linearHash [Fintype α] (v : Vector α) (w : α → ℤ) : ℤ :=
  ∑ a, (v a : ℤ) * w a

def fingerprint [Fintype α] {Q t : ℕ} (v : Vector α)
    (W : Fin t → Sample α Q) : Fin t → ℤ :=
  fun j => linearHash v (fun a => ((W j a).val : ℤ))

noncomputable def vectors [DecidableEq α] {n : ℕ} (N : Network α n) :
    Multiset (Vector α) :=
  (Finset.univ : Finset (Fin n)).val.map (fun i => pathCount N i)

/-- Cardinality of the multiset symmetric difference, without a factor 1/2. -/
def distance {β : Type*} [DecidableEq β] (s t : Multiset β) : ℕ :=
  s.card + t.card - 2 * (s ∩ t).card

noncomputable def muDistance [DecidableEq α] [Fintype α] {m n : ℕ}
    (N : Network α m) (N' : Network α n) : ℕ :=
  distance (vectors N) (vectors N')

noncomputable def estimatedDistance [DecidableEq α] [Fintype α]
    {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : ℕ :=
  distance ((vectors N).map (fun v => fingerprint v W))
    ((vectors N').map (fun v => fingerprint v W))

/-- The actual output of the scalar graph recurrences: no path-count vector
occurs in this definition. -/
def computedSketches {n Q t : ℕ} (N : Network α n)
    (W : Fin t → Sample α Q) : Multiset (Fin t → ℤ) :=
  (Finset.univ : Finset (Fin n)).val.map
    (fun i j => eval N (fun a => ((W j a).val : ℤ)) i)

def computedDistance {m n Q t : ℕ} (N : Network α m) (N' : Network α n)
    (W : Fin t → Sample α Q) : ℕ :=
  distance (computedSketches N W) (computedSketches N' W)

noncomputable def scalarCollisions [DecidableEq α] [Fintype α]
    (Q : ℕ) (v u : Vector α) : Finset (Sample α Q) :=
  Finset.univ.filter (fun w =>
    linearHash v (fun a => ((w a).val : ℤ)) =
      linearHash u (fun a => ((w a).val : ℤ)))

noncomputable def pairCollisions [DecidableEq α] [Fintype α]
    (Q t : ℕ) (v u : Vector α) : Finset (Fin t → Sample α Q) :=
  if v = u then ∅ else Fintype.piFinset (fun _ => scalarCollisions Q v u)

def orderedPairs (M : ℕ) : Finset (Fin M × Fin M) :=
  Finset.univ.filter (fun p => p.1 < p.2)

noncomputable def badSamples [DecidableEq α] [Fintype α]
    {M : ℕ} (Q t : ℕ) (v : Fin M → Vector α) :
    Finset (Fin t → Sample α Q) :=
  (orderedPairs M).biUnion (fun p => pairCollisions Q t (v p.1) (v p.2))

noncomputable def jointFamily [DecidableEq α] {m n : ℕ}
    (N : Network α m) (N' : Network α n) : Fin (m + n) → Vector α :=
  Fin.addCases (fun i => pathCount N i) (fun i => pathCount N' i)

noncomputable def failureSamples [DecidableEq α] [Fintype α]
    {m n : ℕ} (N : Network α m) (N' : Network α n) (Q t : ℕ) :
    Finset (Fin t → Sample α Q) :=
  Finset.univ.filter (fun W => estimatedDistance N N' W ≠ muDistance N N')

end MuFingerprint
