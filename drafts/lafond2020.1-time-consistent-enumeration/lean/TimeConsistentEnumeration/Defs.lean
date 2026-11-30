import Mathlib

namespace TimeConsistentEnumeration

variable {A V : Type*}

def Acyclic (R : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen R v v

/-- Saturated auxiliary graph after attaching a speciation triple under a new
    duplication root. `H` consists of the four species arcs of the triple.
    `J` gives the three outgoing arcs of the new duplication root. The unused
    gene vertices of the all-speciation gadget are isolated and omitted. -/
inductive AttachGraph (R H : V → V → Prop) (J : V → Prop) :
    Option V → Option V → Prop
  | old {u v} : R u v → AttachGraph R H J (some u) (some v)
  | shortcut {u v} : H u v → AttachGraph R H J (some u) (some v)
  | source {v} : J v → AttachGraph R H J none (some v)

/-- The four non-isolated arcs of a three-leaf all-speciation gene gadget. -/
def TripleArcs (r p a b c : V) (u v : V) : Prop :=
  (u = r ∧ v = p) ∨ (u = r ∧ v = c) ∨
  (u = p ∧ v = a) ∨ (u = p ∧ v = b)

/-- The source paper's TC characterization: informative triples are displayed
    and the auxiliary graph is acyclic. -/
def Consistent (requirements : Set A) (display : A → Prop) (R : V → V → Prop) : Prop :=
  (∀ q ∈ requirements, display q) ∧ Acyclic R

def HasCompletion [DecidableEq A] (alphabet : Finset A)
    (accept : List A → Prop) (initial : List A) (remaining : ℕ) : Prop :=
  ∃ suffix : List A, suffix.length = remaining ∧
    (∀ a ∈ suffix, a ∈ alphabet) ∧ accept (initial ++ suffix)

/-- The finite-set semantics of a streaming depth-first traversal. Branch
    disjointness is proved separately, so no global deduplication is required. -/
def pruned [DecidableEq A] (alphabet : Finset A)
    (possible : List A → ℕ → Bool) : ℕ → List A → Finset (List A)
  | 0, p => if possible p 0 then {[]} else ∅
  | n+1, p => if possible p (n+1) then
      alphabet.biUnion (fun a => (pruned alphabet possible n (p ++ [a])).image (List.cons a))
    else ∅

/-- Hierarchies are represented by their cluster sets. An injective integer
    code orders the finitely many binary hierarchies lexicographically. -/
def Owns [DecidableEq A] (binaryTrees : Finset (Finset A))
    (code : Finset A → ℕ) (b h : Finset A) : Prop :=
  b ∈ binaryTrees ∧ h ⊆ b ∧
    ∀ c ∈ binaryTrees, h ⊆ c → code b ≤ code c

def GoodDeletion [DecidableEq A] (binaryTrees : Finset (Finset A))
    (code : Finset A → ℕ) (feasible : Finset A → Prop) (b d : Finset A) : Prop :=
  d ⊆ b ∧ feasible (b \ d) ∧ Owns binaryTrees code b (b \ d)

/-- A graph embedded in a larger universe, whose remaining vertices are
isolated. This records explicitly that unused speciation gene copies have
no effect on time consistency. -/
def GraphCopy {W : Type*} (f : V → W) (R : V → V → Prop) (x y : W) : Prop :=
  ∃ a b, x = f a ∧ y = f b ∧ R a b

/-- Off-depth calls cannot encode a complete species tree and are rejected.
On-depth calls use the actual prefix-extension decision algorithm. -/
def codePossible (depth : ℕ) (decidePrefix : List A → Bool)
    (p : List A) (n : ℕ) : Bool :=
  if p.length + n = depth then decidePrefix p else false

end TimeConsistentEnumeration
