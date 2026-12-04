module
public import CharacterObstructions.Defs

@[expose] public section

open Finset
namespace CharacterObstructions

/-- The eight-state character used in the original construction. -/
def spliceWitness (n i : ℕ) : Char Taxon :=
  { (taxa n).filter (fun x ↦ x.1 ≤ i - 2),
    leaf (i - 1) false, leaf (i - 1) true, cherry i false, cherry i true,
    leaf (i + 2) false, leaf (i + 2) true,
    (taxa n).filter (fun x ↦ i + 3 ≤ x.1) }

private instance separatesDecidable (b : Char Taxon) (A B : Finset Taxon) :
    Decidable (separates b A B) := by
  unfold separates
  infer_instance

private instance displaysDecidable (T : Profile Taxon) (c : Char Taxon) :
    Decidable (displays T c) := by
  unfold displays
  infer_instance

private instance characterDecidable (X : Finset Taxon) (c : Char Taxon) :
    Decidable (isChar X c) := by
  unfold isChar
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem splice_witness_eight :
    ∃ c : Char Taxon, c.card = 8 ∧ rejectsSplice 8 4 c := by
  refine ⟨spliceWitness 8 4, ?_⟩
  unfold rejectsSplice
  decide +kernel

end CharacterObstructions
