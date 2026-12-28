module

public import FixedTierMixing.RotationDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `lem:decode` -/
theorem marked_paths {V : Type*} {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (J : Codes A → V) (B : ℕ)
    (D : Fin m → Codes A → Finset V)
    (back : Codes A → Fin m → Option (Fin m × Codes A))
    (way : ∀ i x y, (∀ j, j ≠ i → x j = y j) → Reach N (D i x ∪ D i y) 3 (J x) (J y))
    (fib : ∀ v, (univ.filter fun x => J x = v).card ≤ B)
    (recover : ∀ i x, ∀ v ∈ D i x, J x = v ∨
      ∃ y j, J y = v ∧ back y j = some (i,x)) :
    ChargedPaths N J (2 * m * B) := by
  refine ⟨D, way, fun v => ?_⟩
  let Y := univ.filter fun x => J x = v
  let pairs := (univ : Finset (Fin m)) ×ˢ Y
  let returns := pairs.image fun z => back z.2 z.1
  let S := univ.filter fun p : Fin m × Codes A => v ∈ D p.1 p.2
  have size : pairs.card ≤ m * B := by
    unfold pairs
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left m (fib v)
  have sub : S.image some ⊆ (pairs.image some) ∪ returns := by
    intro o ho
    obtain ⟨⟨i,x⟩, h, rfl⟩ := mem_image.mp ho
    rcases recover i x v (mem_filter.mp h).2 with he | ⟨y,j,hy,hb⟩
    · exact mem_union_left _ (mem_image.mpr ⟨(i,x), mem_product.mpr
        ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(j,y), mem_product.mpr
        ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hy⟩⟩, hb⟩)
  calc
    S.card = (S.image some).card := (card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ m * B + m * B := add_le_add (card_image_le.trans size) (card_image_le.trans size)
    _ = _ := by ring

end FixedTierMixing.Proof
