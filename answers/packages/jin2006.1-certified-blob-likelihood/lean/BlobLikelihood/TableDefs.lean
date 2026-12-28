module
public import BlobLikelihood.Defs

@[expose] public noncomputable section
namespace BlobLikelihood
open scoped Classical

def Decreasing (f : Message) : Prop :=
  0 ≤ f 3 ∧ f 3 ≤ f 2 ∧ f 2 ≤ f 1 ∧ f 1 ≤ f 0

def PrefixLe (f g : Message) : Prop :=
  f 0 ≤ g 0 ∧ f 0 + f 1 ≤ g 0 + g 1 ∧
  f 0 + f 1 + f 2 ≤ g 0 + g 1 + g 2 ∧
  f 0 + f 1 + f 2 + f 3 ≤ g 0 + g 1 + g 2 + g 3

def Represents (S : Finset Message) (bestMessage : Message) : Prop :=
  bestMessage ∈ S ∧ ∀ f ∈ S, Decreasing f ∧ PrefixLe f bestMessage

def joinTable (op : Message → Message → Message)
    (S T : Finset Message) : Finset Message :=
  (S.product T).image fun p => op p.1 p.2

/-- The operator maps ordered messages and their outside contexts into the same cone. -/
def PreservesOrder (op : Message → Message → Message) : Prop :=
  (∀ f g, Decreasing f → Decreasing g → Decreasing (op f g)) ∧
  (∀ c g, Decreasing c → Decreasing g →
    ∃ a, Decreasing a ∧ ∀ f, contextScore c (op f g) = contextScore a f) ∧
  (∀ c f, Decreasing c → Decreasing f →
    ∃ b, Decreasing b ∧ ∀ g, contextScore c (op f g) = contextScore b g)

def rankScore (f : Message) : ℝ := 4*f 0 + 3*f 1 + 2*f 2 + f 3

def jcJoin (f g : Message) := stem (fun a => f a * g a)

end BlobLikelihood
