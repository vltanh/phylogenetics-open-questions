module

public import SoftCluster.Defs

@[expose] public section

noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A full hierarchy consisting of nonempty input-compatible clusters. -/
def Admissible (F H : Finset (Finset α)) : Prop :=
  FullHierarchy H ∧ ∅ ∉ H ∧ ∀ C ∈ H, Stable F C

/-- Moving `b` beside `a` takes the inverse image under `b ↦ a`. -/
def move (a b : α) (B : Finset α) : Finset α :=
  Finset.univ.filter (fun x => (if x = b then a else x) ∈ B)

/-- Restore the two leaf singletons after moving `b` beside `a`. -/
def movedHierarchy (a b : α) (H : Finset (Finset α)) : Finset (Finset α) :=
  insert {a} (insert {b} ((H.image (move a b)).erase ∅))

def MaximumHierarchy (F H : Finset (Finset α)) : Prop :=
  Admissible F H ∧ ∀ K, Admissible F K → K.card ≤ H.card

end SoftCluster
