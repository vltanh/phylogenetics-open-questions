module
public import ObstructionInduction
public import ObstructionNumbers
import Mathlib.Tactic

@[expose] public section
namespace UniversalHeight
open LeafGrowth Obstruction

/-- These nineteen twelve-tip patterns are already incompatible within a
budget of twenty-seven host tips. Their displayed order is the enumeration
used in ObstructionWitnesses. -/
theorem nineteen_obstruction_lower (H : Tree)
    (h : ∀j:Fin 19,Emb (pat ⟨40+j.val,by omega⟩) H) : 28≤leaves H := by
  apply obstruction_lower_of_layers checked_layers H (contains_of_emb (by decide) ?_)
  have indices : ∀ i : Ix, (target.testBit i.val = true) → ((40 : Nat) ≤ i.val ∧ i.val < 59) := by decide +kernel
  intro i bit
  obtain ⟨lo,hi⟩ := indices i bit
  let j : Fin 19 := ⟨i.val-40,by omega⟩
  have d : (⟨40+j.val,by dsimp [j];omega⟩:Ix)=i := Fin.ext (by dsimp [j];omega)
  simpa only [d] using h j

/-- Seven specific twelve-tip shapes. Their canonical enumeration ranks
are 667,743,772,829,847,849,793 respectively. -/
def heightDemand (i : Fin 7) : Tree := pat (![44,47,48,56,57,58,59] i)

set_option maxRecDepth 20000 in
/-- These seven shapes together with the thirteen-tip caterpillar require
at least twenty-nine host leaves. -/
theorem eight_obstruction_lower (H : Tree) (h : ∀i,Emb (heightDemand i) H)
    (c : Emb (cat 12) H) : 29≤leaves H := by
  apply height_obstruction_of_layers checked_layers H (contains_of_emb (by decide) ?_)
  have spec : ∀i:Ix,heightTarget.testBit i=true →
      pat i=cat 12 ∨ ∃j:Fin 7,pat i=heightDemand j := by decide +kernel
  intro i b
  rcases spec i b with eq|⟨j,eq⟩
  · rwa [eq]
  · rw [eq]; exact h j

/-- A twelve-universal rooted binary tree has at least twenty-eight leaves. -/
theorem universal_twelve_lower (H : Tree) (u : Universal 12 H) : 28≤leaves H :=
  universal_lower_of_layers checked_layers H u

/-- Every smallest twelve-universal host has the forced height eleven. -/
theorem universal_twelve_min_height (H : Tree) (u : Universal 12 H) (size : leaves H=28) :
    height H=11 := universal_height_of_layers checked_layers H u size

end UniversalHeight
