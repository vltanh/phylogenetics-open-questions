module

public import CuttableEncoding.KernelDefs
public import CuttableEncoding.FrameDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

/-- Pin pairs have distinct ends, all non-pins have degree at least two
and every residual component meets a marked edge. -/
def Kernel.Attached {V I : Type} (K : Kernel V I) : Prop :=
  (∀ i, K.pin i false ≠ K.pin i true) ∧
  (∀ v, (∃ i b, v = K.pin i b) ∨ ∃ x y, K.rest.Adj v x ∧ K.rest.Adj v y ∧ x ≠ y) ∧
  ∀ C : K.rest.ConnectedComponent, ∃ i b, K.rest.connectedComponentMk (K.pin i b) = C

/-- Each represented edge of the tree of bridges consists of one bridge. -/
def Skeleton.Unit {X : Type} (S : Skeleton X) : Prop :=
  (∀ P ∈ S.centers, ∀ a, Pendant P a → S.arm P a = 1) ∧
  ∀ P ∈ S.centers, ∀ Q ∈ S.centers, Neighbor P Q → S.link P Q = 1

end CuttableEncoding
