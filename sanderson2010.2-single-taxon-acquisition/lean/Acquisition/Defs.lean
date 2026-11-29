module
public import Mathlib

/-! # Taxon acquisition and the four-way partition criterion -/
@[expose] public section
namespace Acquisition

/-- The three distinguished taxa and the ordinary taxa of the Set Cover instance. -/
inductive Taxon (U : Type*) where
  | a | b | c | item (x : U)
  deriving DecidableEq

/-- The initial three fixed loci and one editable locus for each candidate index. -/
inductive Locus (I : Type*) where
  | omitA | omitB | anchors | candidate (i : I)
  deriving DecidableEq

variable {U I : Type*}

/-- Incidence after selecting a set P of purchases, each of which sequences a at its locus. -/
def present (S : I → Set U) (P : Set I) : Locus I → Taxon U → Prop
  | .omitA, t => t ≠ .a
  | .omitB, t => t ≠ .b
  | .anchors, .item _ => False
  | .anchors, _ => True
  | .candidate i, .a => i ∈ P
  | .candidate _, .b | .candidate _, .c => True
  | .candidate i, .item x => x ∈ S i

/-- Every partition into four nonempty parts has representatives in a common locus. -/
def FourWay {X L : Type*} (M : L → X → Prop) : Prop :=
  ∀ f : X → Fin 4, Function.Surjective f → ∃ l, ∀ j, ∃ x, M l x ∧ f x = j

def Covers (S : I → Set U) (P : Set I) : Prop :=
  ∀ x, ∃ i ∈ P, x ∈ S i

end Acquisition

namespace Acquisition
variable {X L : Type*}

/-- A row meets every part of this four-colouring. -/
def Hits (q : X → Fin 4) (r : X → Prop) : Prop :=
  ∀ j, ∃ t, r t ∧ q t = j

/-- Each eligible row can receive a single designated taxon. Rows outside E are frozen. -/
def augment (M : L → X → Prop) (x : L → X) (P : Set L) (i : L) (t : X) : Prop :=
  M i t ∨ (i ∈ P ∧ t=x i)

end Acquisition
