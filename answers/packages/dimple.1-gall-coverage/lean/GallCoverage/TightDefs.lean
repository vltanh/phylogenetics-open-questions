module

public import GallCoverage.SideDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageDraft

open Finset

variable {S : Type*}

def Fan.turn (f : Fan) := if f.paired && f.size == 2 then 1 else 0

def sameStabilizer (G : Type*) [Group G] [MulAction G S] (u v : S) : Prop :=
  ∀ g : G, g • u = u ↔ g • v = v

noncomputable def doubleOrbit (G : Type*) [Group G] [Fintype G] [MulAction G S]
    (s : S) : Prop := by
  classical exact (univ.image (fun g : G => g • s)).card = 2

/-- A size-two arc orbit either originates at a folded split or reticulation,
or inherits its action from an earlier size-two orbit. -/
structure Motion (G S : Type*) [Group G] [Fintype G] [MulAction G S] (e d : ℕ) where
  source : (Fin e ⊕ Fin d) → S
  depth : S → ℕ
  trace : ∀ s, doubleOrbit G s →
    (∃ i, sameStabilizer G s (source i)) ∨
      ∃ t, depth t < depth s ∧ doubleOrbit G t ∧ sameStabilizer G s t

def properFits {X : Type*} (G : Type*) [Group G] [MulAction G S]
    (f t : X → S) (M : Finset X) : Prop :=
  ∀ B ⊂ M, ∃ g : G, aligns f t B g

end GallCoverageDraft
