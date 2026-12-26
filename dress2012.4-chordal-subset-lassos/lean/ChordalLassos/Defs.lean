import Mathlib

/-!
The graph-independent binary-tree interface is explicit.  It contains only
compatibility of vertex branch partitions and the singleton parent branch in
every restriction.  It contains no cover, triangle, shelling or metric claim.
Ordinary finite binary trees satisfy this interface by the argument in the paper.
This interface-to-graph interpretation is not compiled or proved here.
-/
namespace ChordalLassos

universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]

structure CordGraph (X : Type u) where
  edge : X → X → Prop
  symm : Symmetric edge
  loopless : Irreflexive edge

def Active (branch : I → X → Fin 3) (S : Finset X) (v : I) : Prop :=
  ∀ i : Fin 3, ∃ a ∈ S, branch v a = i

def SingletonBranch (branch : I → X → Fin 3) (S : Finset X)
    (v : I) (x : X) : Prop :=
  ∀ a ∈ S, branch v a = branch v x → a = x

structure BinaryBranchSystem (X : Type u) (I : Type v) [DecidableEq X] where
  branch : I → X → Fin 3
  compatible : ∀ u v : I, u ≠ v →
    ∃ i j : Fin 3, ∀ a : X, branch u a = i ∨ branch v a = j
  parent_exists : ∀ (S : Finset X) (x : X), x ∈ S → 3 ≤ S.card →
    ∃ v : I, Active branch S v ∧ SingletonBranch branch S v x

def SimplicialOn (G : CordGraph X) (S : Finset X) (x : X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.edge x a → G.edge x b → G.edge a b

/-- The hereditary simplicial-vertex characterization of finite chordal graphs.
The standard equivalence with absence of induced cycles is an external input. -/
def ChordalOn (G : CordGraph X) (S : Finset X) : Prop :=
  ∀ R : Finset X, R ⊆ S → R.Nonempty → ∃ x ∈ R, SimplicialOn G R x

def Covers (B : BinaryBranchSystem X I) (G : CordGraph X) (S : Finset X) : Prop :=
  ∀ v : I, Active B.branch S v → ∀ i j : Fin 3, i ≠ j →
    ∃ a ∈ S, ∃ b ∈ S, B.branch v a = i ∧ B.branch v b = j ∧ G.edge a b

def TriangleAt (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (v : I) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    G.edge a b ∧ G.edge a c ∧ G.edge b c ∧
    B.branch v a ≠ B.branch v b ∧ B.branch v a ≠ B.branch v c ∧
    B.branch v b ≠ B.branch v c

def TripletCover (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) : Prop :=
  ∀ v : I, Active B.branch S v → TriangleAt B G S v

/-- The branch criterion for the displayed quartet ab|cd. -/
def Quartet (B : BinaryBranchSystem X I) (a b c d : X) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  ∃ v : I, B.branch v a ≠ B.branch v b ∧
    B.branch v c = B.branch v d ∧
    B.branch v a ≠ B.branch v c ∧ B.branch v b ≠ B.branch v c

/-- Derivation by observed cords, symmetry, and genuine five-cord shelling steps. -/
inductive Derivable (Q : X → X → X → X → Prop) (E : X → X → Prop) : X → X → Prop
  | observed {a b} : E a b → Derivable Q E a b
  | flip {a b} : Derivable Q E a b → Derivable Q E b a
  | quartet {a b c d} : Q a b c d →
      Derivable Q E a b → Derivable Q E c d → Derivable Q E a d →
      Derivable Q E b c → Derivable Q E b d → Derivable Q E a c

def CompleteClosure (Q : X → X → X → X → Prop) (E : X → X → Prop)
    (S : Finset X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Derivable Q E a b

/-- An oriented representative for each selected unordered cord. -/
def CordRel (H : Finset (X × X)) (a b : X) : Prop :=
  (a, b) ∈ H ∨ (b, a) ∈ H

def EdgesOn (H : Finset (X × X)) (S : Finset X) : Prop :=
  ∀ p ∈ H, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2

def EdgesIn (H : Finset (X × X)) (G : CordGraph X) : Prop :=
  ∀ p ∈ H, G.edge p.1 p.2

def NoReverse (H : Finset (X × X)) : Prop :=
  ∀ a b, (a, b) ∈ H → (b, a) ∉ H

def FreshExtension (H : Finset (X × X)) (x y z : X) : Finset (X × X) :=
  insert (x, y) (insert (x, z) H)

def SymmetricDistance (d : X → X → ℝ) : Prop := ∀ a b, d a b = d b a

def FourPoint (d : X → X → ℝ) : Prop :=
  ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)

def StrictQuartets (Q : X → X → X → X → Prop) (d : X → X → ℝ) : Prop :=
  ∀ a b c e, Q a b c e →
    d a b + d c e < d a e + d b c ∧
    d a c + d b e = d a e + d b c

end ChordalLassos
