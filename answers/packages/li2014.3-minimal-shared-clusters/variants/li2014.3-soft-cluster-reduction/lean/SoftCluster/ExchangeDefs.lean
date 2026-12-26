import SoftCluster.Defs

/-! Definitions for the maximum-hierarchy exchange statement. No axioms or
problem-specific theorems occur here. -/
noncomputable section
namespace SoftCluster
variable {α : Type*} [DecidableEq α] [Fintype α]

-- BEGIN EXCHANGE DEFINITIONS
/-- A full hierarchy consisting of nonempty input-compatible clusters. -/
def Admissible (F H : Finset (Finset α)) : Prop :=
  FullHierarchy H ∧ ∅ ∉ H ∧ ∀ C ∈ H, Stable F C

/-- Move taxon `b` beside `a`: take the inverse image of the map `b ↦ a`.
The inverse image of the old singleton `b` is empty. -/
def move (a b : α) (B : Finset α) : Finset α :=
  Finset.univ.filter (fun x => (if x = b then a else x) ∈ B)

/-- Restore the two leaf singletons after moving `b` beside `a`. -/
def movedHierarchy (a b : α) (H : Finset (Finset α)) : Finset (Finset α) :=
  insert {a} (insert {b} ((H.image (move a b)).erase ∅))

def MaximumHierarchy (F H : Finset (Finset α)) : Prop :=
  Admissible F H ∧ ∀ K, Admissible F K → K.card ≤ H.card
-- END EXCHANGE DEFINITIONS

end SoftCluster
