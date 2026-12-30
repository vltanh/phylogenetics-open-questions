module

public import FixedTierMixing.GrowthDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

/-- A finite strict topological ranking and simplicity. -/
def SimpleDAG (A : ArcBag) : Prop :=
  A.Nodup ∧ ∃ m : ℕ, ∃ level : ℕ → ℕ, (∀ v, level v < m) ∧
    ∀ x y, (x,y) ∈ A → level x < level y

def Legal (A B : ArcBag) : Prop :=
  SimpleDAG B ∧ A.map Prod.snd = B.map Prod.snd ∧ A.map Prod.fst = B.map Prod.fst

def HeadEdit (A B : ArcBag) : Prop :=
  ∃ (M : ArcBag) (u v p c q b : ℕ),
    A = M + arc u v + arc p v + arc v c + arc q b ∧
    B = M + arc u v + arc p c + arc q v + arc v b

def noExit (A : ArcBag) (x : ℕ) := ∀ y, (x,y) ∉ A
def noEntry (A : ArcBag) (x : ℕ) := ∀ y, (y,x) ∉ A

end FixedTierMixing
