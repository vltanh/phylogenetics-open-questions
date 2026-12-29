module

public import AnchoredCycle.OrderDefs

@[expose] public section

namespace AnchoredCycle.Sparse

variable {α : Type*} [DecidableEq α]

def anchored (s : Color → α → α) (i : α) : CycleQ (Option α) :=
  cycleQ none (some (s 0 i)) (some (s 1 i)) (some (s 2 i))

variable [Fintype α]

def system (s : Color → α → α) := Finset.univ.image (anchored s)

/-- Every bounded set of premises has a cycle realization.
The only anchored cycle consequences are premises, and a query
omitting the anchor always has a counterexample. -/
def Barrier (d : ℕ) (s : Color → α → α) : Prop :=
  Function.Injective (fun i => (anchored s i).support) ∧
  SparseSupport (system s) ∧ QnetClosed (liftCycles (system s)) ∧
  (∀ n : Cactus α, On Finset.univ n → ¬ ∀ i, Displays n (T s i)) ∧
  ∀ F : Finset α, F.card ≤ d →
    (∃ l, Reads s F l ∧ On Finset.univ (singleCycle l) ∧
      ∀ i ∈ F, Displays (singleCycle l) (T s i)) ∧
    (∀ a b c, (∀ l, Reads s F l → Between l ⟨a,b,c⟩) → Stated s F a b c) ∧
    (∀ a b c e, [a,b,c,e].Nodup → ∃ l, Reads s F l ∧ ¬ Chord l a b c e)

end AnchoredCycle.Sparse
