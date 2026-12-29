module

public import SwitchingPruning.Defs

@[expose] public section
namespace SwitchingPruning

noncomputable section

open scoped BigOperators

variable {V : Type*}

/-- A selected arc in the tree obtained by leaf pruning. -/
def Active {N : RankedNetwork V} (p : Switching N) (L : Set V) (u v : V) : Prop :=
  p.arc u v ∧ Live p.arc L v

def Reaches (N : RankedNetwork V) (L : Set V) (D : V → V → Prop) : Prop :=
  ∀ l ∈ L, Walk D N.root l

def Respects {N : RankedNetwork V} (p : Switching N) (D : V → V → Prop) : Prop :=
  ∀ v, v ≠ N.root → Walk D N.root v →
    D (p.parent v) v ∧ Walk D N.root (p.parent v)

def Keep (N : RankedNetwork V) (u v a b : V) : Prop :=
  N.arc a b ∧ (a = u → b = v)

def Other {N : RankedNetwork V} (p : Switching N) (L : Set V) (u v : V) : Prop :=
  ∃ w, w ≠ v ∧ Active p L u w

def Retained {N : RankedNetwork V} (p : Switching N) (L : Set V) (u : V) : Prop :=
  u ∈ L ∨ ∃ v, Active p L u v ∧ Other p L u v

def bit (A : Prop) : ℕ := by
  classical
  exact if A then 1 else 0

def flag (N : RankedNetwork V) (L : Set V) (u v : V) : ℕ :=
  bit (¬Reaches N L (Keep N u v))

def charge {N : RankedNetwork V} (p : Switching N) (L : Set V) (u v : V) : ℕ :=
  bit (Other p L u v)

def Sinks (N : RankedNetwork V) (L : Set V) : Prop :=
  ∀ u ∈ L, ∀ v, ¬N.arc u v

/-- A taxon-spanning directed subtree, possibly with a stem and subdivided edges. -/
structure Span (N : RankedNetwork V) (L : Set V) (r : V) (D : V → V → Prop) : Prop where
  edges : ∀ u v, D u v → N.arc u v
  rooted : ∀ u v, D u v → Walk D r u
  complete : ∀ l ∈ L, Walk D r l
  supported : ∀ u v, D u v → Live D L v
  unique : ∀ a b v, D a v → D b v → a = b

end

end SwitchingPruning
