import SoftCluster.ExchangeDefs

/-! Literal quotient taxa and image/preimage transport; theorem-free definitions. -/
noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α]

-- BEGIN QUOTIENT DEFINITIONS
/-- `none` is the new taxon representing A; all outside taxa retain their identity. -/
abbrev Quotient (A : Finset α) := Option {x : α // x ∉ A}

def collapse (A : Finset α) (x : α) : Quotient A :=
  if h : x ∈ A then none else some ⟨x, h⟩

def push (A C : Finset α) : Finset (Quotient A) := C.image (collapse A)

def pull [Fintype α] (A : Finset α) (B : Finset (Quotient A)) : Finset α :=
  Finset.univ.filter (fun x => collapse A x ∈ B)

def quotientFamily (A : Finset α) (F : Finset (Finset α)) :
    Finset (Finset (Quotient A)) := F.image (push A)

def projectHierarchy (A : Finset α) (H : Finset (Finset α)) :
    Finset (Finset (Quotient A)) := H.image (push A)

def leafFamily (A : Finset α) : Finset (Finset α) := A.image (fun x => {x})

def liftHierarchy [Fintype α] (A : Finset α) (H : Finset (Finset (Quotient A))) :
    Finset (Finset α) := H.image (pull A) ∪ leafFamily A

def Saturated (A C : Finset α) : Prop := A ⊆ C ∨ Disjoint A C
-- END QUOTIENT DEFINITIONS

end SoftCluster
