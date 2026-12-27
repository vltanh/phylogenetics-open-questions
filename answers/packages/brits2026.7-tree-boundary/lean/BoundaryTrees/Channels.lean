module

public import BoundaryTrees.Coordinates

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

structure Law where
  model : Model
  ctmc : Bool
  strict : Bool

def Law.accepts (D : Law) (f : Spectrum) : Prop :=
  allowed D.model D.ctmc f ∧ (D.strict = true → ∀ h ≠ 0, f h < 1)

def shrink (f : Spectrum) (c : ℝ) : Spectrum := fun h => if h = 0 then 1 else c * f h

def inverse (f : Spectrum) : Spectrum := fun h => (f h)⁻¹

variable {X : Type} [DecidableEq X]

def Law.admits (D : Law) (S : Finset (Finset X)) (s : Finset X) (f : Spectrum) :=
  if s ∈ S then D.accepts f else f = identity

def Law.channels (D : Law) (S : Finset (Finset X)) (a : Finset X → Spectrum) :=
  ∀ s, D.admits S s (a s)

def Law.meet (D : Law) (S T : Finset (Finset X)) (s : Finset X) (r : Spectrum) : Prop :=
  (s ∈ S → s ∈ T → modelEqualities D.model r) ∧
  (s ∉ T → D.accepts r) ∧ (s ∉ S → D.accepts (inverse r))

def Law.slice (D : Law) (S : Finset (Finset X)) (U : Signal X) : Set (Signal X) :=
  {q | ∃ a, D.channels S a ∧ q = extend U S a}

variable [Fintype X]

def Law.fit (D : Law) (S T : Finset (Finset X)) (U V : Signal X) :=
  agrees (S ∪ T) U V ∧ ∀ s ∈ S ∪ T, D.meet S T s (correction U V s)

def offset (U V : Signal X) (a : Finset X → Spectrum) (s : Finset X) : Spectrum :=
  fun h => a s h / correction U V s h

def Law.joint (D : Law) (S T : Finset (Finset X)) (U V : Signal X) : Set (Signal X) :=
  {q | agrees (S ∪ T) U V ∧ ∃ a, D.channels S a ∧ q = extend U S a ∧
    ∀ s ∈ S ∪ T, D.admits T s (offset U V a s)}

end
end BoundaryTrees
