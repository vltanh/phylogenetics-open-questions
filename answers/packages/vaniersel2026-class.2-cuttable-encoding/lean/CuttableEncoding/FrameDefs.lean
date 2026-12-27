module

public import CuttableEncoding.Defs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncoding

abbrev Branch (X : Type) := X → X → Prop

def Separate {X : Type} (P : Branch X) (a b c : X) :=
  ¬P a b ∧ ¬P a c ∧ ¬P b c

def Neighbor {X : Type} (P Q : Branch X) :=
  ∃ a b, ∀ t, P a t ↔ ¬Q b t

def Pendant {X : Type} (P : Branch X) (a : X) := ∀ t, P a t → a = t

structure Skeleton (X : Type) where
  centers : Set (Branch X)
  link : Branch X → Branch X → ℕ
  arm : Branch X → X → ℕ

namespace Skeleton

variable {X : Type} (S T : Skeleton X)

def Valid :=
  (∀ P ∈ S.centers, Equivalence P ∧ ∃ a b c, Separate P a b c) ∧
  (∀ a b c, ∀ P ∈ S.centers, ∀ Q ∈ S.centers, Separate P a b c → Separate Q a b c → P = Q) ∧
  (∀ P Q, S.link P Q ≠ 0 → P ∈ S.centers ∧ Q ∈ S.centers ∧ Neighbor P Q) ∧
  (∀ P a, S.arm P a ≠ 0 → P ∈ S.centers ∧ Pendant P a)

def Together (a b c d : X) := ∃ P ∈ S.centers, Separate P a b c ∧ Separate P a b d

def Expose (a b c : X) (P : Branch X) := P ∈ S.centers ∧ Separate P a b c

def Cards :=
  (∀ a b c d, S.Together a b c d ↔ T.Together a b c d) ∧
  (∀ a b c, ∀ P Q, S.Expose a b c P → T.Expose a b c Q →
    Pendant P a → Pendant Q a → S.arm P a = T.arm Q a) ∧
  (∀ a b c d, ∀ P Q R U, S.Expose a b c P → T.Expose a b c Q →
    S.Expose c d a R → T.Expose c d a U →
    Neighbor P R → Neighbor Q U → S.link P R = T.link Q U)

end Skeleton

end CuttableEncoding
