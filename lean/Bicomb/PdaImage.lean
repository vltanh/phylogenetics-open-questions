module

public import Bicomb.PdaDefs

@[expose] public noncomputable section

namespace Bicomb
open scoped Classical

theorem binary_image {s : Labels} {t : Hierarchy} (ht : Binary s t) (σ : Equiv.Perm ℕ) :
    Binary (s.image σ) (t.image (Finset.image σ)) := by
  induction ht with
  | leaf i => simpa using Binary.leaf (σ i)
  | node ha hb hd iha ihb =>
    simp only [fork, Finset.image_insert, Finset.image_union]
    refine Binary.node iha ihb (Finset.disjoint_left.mpr fun i hi hj => ?_)
    obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hj
    exact Finset.disjoint_left.mp hd hj' (σ.injective he ▸ hk)

theorem binary_image_iff (s : Labels) (t : Hierarchy) (σ : Equiv.Perm ℕ) :
    Binary (s.image σ) (t.image (Finset.image σ)) ↔ Binary s t := by
  refine ⟨fun hb => ?_, fun hb => binary_image hb σ⟩
  simpa [Finset.image_image, Function.comp_def] using binary_image hb σ.symm

theorem pda_exchangeable : Exchangeable pdaLaw := by
  intro x _ h σ
  simp only [pdaLaw, binary_image_iff, Finset.card_image_of_injective _ σ.injective]

end Bicomb
