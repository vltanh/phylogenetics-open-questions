module

public import RootedEdgeSupport.Defs
public import Mathlib.Data.Sym.Sym2

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

/-- A taxon retains its name. Internal names are natural numbers. -/
abbrev Node (A : Type u) := A ⊕ ℕ
abbrev Link (A : Type u) := Sym2 (Node A) ⊕ (Node A × Node A)
abbrev Token (A : Type u) := Link A × ℕ
abbrev Graph (A : Type u) := Finset (Token A)
abbrev Renaming := Equiv.Perm ℕ

variable {A : Type u}

def vertex (p : Renaming) : Node A ≃ Node A := (Equiv.refl A).sumCongr p

def rename (p : Renaming) : Link A → Link A
  | .inl z => .inl (z.map (vertex p))
  | .inr (u,v) => .inr (vertex p u,vertex p v)

def token (p : Renaming) (t : Token A) : Token A := (rename p t.1,t.2)

def endpoints : Link A → Sym2 (Node A)
  | .inl z => z
  | .inr (u,v) => s(u,v)

def packed (G : Graph A) : Prop :=
  ∀ t ∈ G, ∀ i ≤ t.2, (t.1,i) ∈ G

variable [DecidableEq A]

def names (p : Renaming) (G : Graph A) : Graph A := G.image (token p)

def orbit (G : Graph A) : Set (Graph A) := {H | ∃ p, names p G = H}

abbrev Topology (A : Type u) [DecidableEq A] :=
  {X : Set (Graph A) // ∃ G : Graph A, orbit G = X}

def topology (G : Graph A) : Topology A := ⟨orbit G,G,rfl⟩

def residual (G H : Graph A) : ℕ := max (G \ H).card (H \ G).card

def alignment (G H : Graph A) : ℕ :=
  sInf {n : ℕ | ∃ p : Renaming, residual (names p G) H = n}

def distance (X Y : Topology A) : ℕ :=
  sInf {n : ℕ | ∃ G ∈ X.val, ∃ H ∈ Y.val, residual G H = n}

def under (G : Graph A) (x y : Node A) : Prop :=
  ∃ t ∈ G, endpoints t.1 = s(x,y)

def afterCut (G : Graph A) (e : Link A) (x y : Node A) : Prop :=
  ∃ t ∈ G, t.1 ≠ e ∧ endpoints t.1 = s(x,y)

def sides (G : Graph A) (e : Link A) : Set (Set A) :=
  {S | ∃ x ∈ endpoints e, S = {a | ∃ n, MovePath (afterCut G e) x (.inl a) n}}

def localNode (G : Graph A) (e : Link A) (r : ℕ) (x : Node A) : Prop :=
  ∃ y ∈ endpoints e, ∃ n ≤ r, MovePath (under G) y x n

def inside (G : Graph A) (e : Link A) (r : ℕ) (f : Link A) : Prop :=
  ∀ x ∈ endpoints f, localNode G e r x

def mask (simple : Bool) (t : Token A) : Token A :=
  (t.1,if simple then 0 else t.2)

open Classical in
def patch (G : Graph A) (e : Link A) (r : ℕ) (simple : Bool) : Graph A :=
  (G.filter fun t => inside G e r t.1).image (mask simple)

def environment (G : Graph A) (e : Link A) : Set (Graph A × Link A) :=
  {z | ∃ p, z = (names p G,rename p e)}

def context (r : ℕ) (simple : Bool) (G : Graph A) (t : Token A) :=
  (sides G t.1,environment (patch G t.1 r simple) t.1)

end Net

end RootedEdgeSupport
