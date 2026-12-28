module

public import FixedTierMixing.GrowthDefs
public import FixedTierMixing.ProductDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

/-- A word of length k describes a tree with k+1 labelled leaves. -/
abbrev Word (k : ℕ) := Codes (fun i : Fin k => Fin (2*i.val+1))

def roster : ℕ → Multiset ℕ
  | 0 => {1}
  | k+1 => roster k + {2*k+2} + {2*k+3}

def branches : ℕ → Multiset ℕ
  | 0 => {0}
  | k+1 => branches k + {2*k+2} + {2*k+2}

def initialPart {k : ℕ} (w : Word (k+1)) : Word k := fun i => w i.castSucc

def target {k : ℕ} (w : Word (k+1)) : ℕ := (w (Fin.last k)).val + 1

def encode : (k : ℕ) → Word k → ArcBag
  | 0, _ => arc 0 1
  | k+1, w => grow (encode k (initialPart w)) (target w) (2*k+2) (2*k+3)

def rename (σ : ℕ → ℕ) (A : ArcBag) : ArcBag :=
  A.map fun e => (σ e.1,σ e.2)

def LabelledIso (A B : ArcBag) : Prop :=
  ∃ σ : Equiv.Perm ℕ, σ 0 = 0 ∧ (∀ i, σ (2*i+1) = 2*i+1) ∧ rename σ A = B

end FixedTierMixing
