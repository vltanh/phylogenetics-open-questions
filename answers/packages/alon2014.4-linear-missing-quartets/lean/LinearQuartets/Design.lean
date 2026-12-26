module
public import LinearQuartets.Defs

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false


@[simp] theorem mem_affineHole (i j : ℕ) (p : TaggedTaxon) :
    p ∈ affineHole i j ↔ p.2 = affineCoordinate i j p.1 := by
  rcases p with ⟨t,x⟩
  simp only [affineHole,mem_image,mem_univ,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨a,rfl,he⟩
    exact he.symm
  · intro h
    exact ⟨t,rfl,h.symm⟩

@[simp] theorem affineHole_card (i j : ℕ) : (affineHole i j).card = 4 := by
  have hi : Function.Injective (fun t : Fin 4 => (t,affineCoordinate i j t)) := by
    intro a b h
    exact congrArg Prod.fst h
  simpa [affineHole] using card_image_of_injective (univ : Finset (Fin 4)) hi

theorem two_coordinates_determine (i j k l : ℕ) (a b : Fin 4) (hab : a ≠ b)
    (ha : affineCoordinate i j a = affineCoordinate k l a)
    (hb : affineCoordinate i j b = affineCoordinate k l b) : i = k ∧ j = l := by
  fin_cases a <;> fin_cases b <;> simp_all [affineCoordinate] <;> omega

theorem affine_holes_linear (i j k l : ℕ) (hne : (i,j) ≠ (k,l)) :
    (affineHole i j ∩ affineHole k l).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  have hp1 := (mem_affineHole i j p).mp (mem_inter.mp hp).1
  have hp2 := (mem_affineHole k l p).mp (mem_inter.mp hp).2
  have hq1 := (mem_affineHole i j q).mp (mem_inter.mp hq).1
  have hq2 := (mem_affineHole k l q).mp (mem_inter.mp hq).2
  by_cases ht : p.1 = q.1
  · apply Prod.ext ht
    exact hp1.trans ((congrArg (affineCoordinate i j) ht).trans hq1.symm)
  · have h := two_coordinates_determine i j k l p.1 q.1 ht
      (hp1.symm.trans hp2) (hq1.symm.trans hq2)
    exact False.elim (hne (Prod.ext h.1 h.2))

private theorem affineHole_injective : Function.Injective (fun p : ℕ × ℕ => affineHole p.1 p.2) := by
  intro p q he
  change affineHole p.1 p.2 = affineHole q.1 q.2 at he
  have ha : (0,p.1) ∈ affineHole q.1 q.2 := he ▸ (by simp [affineCoordinate] : (0,p.1) ∈ affineHole p.1 p.2)
  have hb : (1,p.2) ∈ affineHole q.1 q.2 := he ▸ (by simp [affineCoordinate] : (1,p.2) ∈ affineHole p.1 p.2)
  apply Prod.ext
  · simpa [affineCoordinate] using ha
  · simpa [affineCoordinate] using hb

@[simp] theorem affineHoles_card (m : ℕ) : (affineHoles m).card = m*m := by
  rw [affineHoles,card_image_of_injective _ affineHole_injective]
  simp

@[simp] theorem tagBlock_card (t : Fin 4) (k : ℕ) : (tagBlock t k).card = k := by
  have hi : Function.Injective (fun x : ℕ => (t,x)) := by intro x y h; exact congrArg Prod.snd h
  simpa [tagBlock] using card_image_of_injective (range k) hi

private theorem blocks_disjoint (a b : Fin 4) (k l : ℕ) (hab : a ≠ b) :
    Disjoint (tagBlock a k) (tagBlock b l) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨x,_,hx⟩ := mem_image.mp hp
  obtain ⟨y,_,hy⟩ := mem_image.mp hq
  exact hab (congrArg Prod.fst (hx.trans hy.symm))

@[simp] theorem affineGround_card (m : ℕ) : (affineGround m).card = 7*m := by
  have h01 := blocks_disjoint 0 1 m m (by decide)
  have h02 := blocks_disjoint 0 2 m (2*m) (by decide)
  have h03 := blocks_disjoint 0 3 m (3*m) (by decide)
  have h12 := blocks_disjoint 1 2 m (2*m) (by decide)
  have h13 := blocks_disjoint 1 3 m (3*m) (by decide)
  have h23 := blocks_disjoint 2 3 (2*m) (3*m) (by decide)
  have h012 : Disjoint (tagBlock 0 m ∪ tagBlock 1 m) (tagBlock 2 (2*m)) :=
    disjoint_union_left.mpr ⟨h02,h12⟩
  have h0123 : Disjoint ((tagBlock 0 m ∪ tagBlock 1 m) ∪ tagBlock 2 (2*m)) (tagBlock 3 (3*m)) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h03,h13⟩,h23⟩
  rw [affineGround,card_union_of_disjoint h0123,card_union_of_disjoint h012,
    card_union_of_disjoint h01]
  simp only [tagBlock_card]
  omega

theorem affineHole_subset_ground (m i j : ℕ) (hi : i < m) (hj : j < m) :
    affineHole i j ⊆ affineGround m := by
  intro p hp
  obtain ⟨t,_,rfl⟩ := mem_image.mp hp
  fin_cases t <;> simp [affineGround,tagBlock,affineCoordinate] <;> omega

/-- An elementary infinite family with m² linear holes on 7m taxa. -/
theorem quadratic_linear_design (m : ℕ) :
    (affineGround m).card = 7*m ∧ (affineHoles m).card = m*m ∧
    (∀ H ∈ affineHoles m, H.card = 4 ∧ H ⊆ affineGround m) ∧
    (∀ A ∈ affineHoles m, ∀ B ∈ affineHoles m, A ≠ B → (A ∩ B).card ≤ 1) := by
  refine ⟨affineGround_card m,affineHoles_card m,?_,?_⟩
  · intro H hH
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hH
    have hi := mem_range.mp (mem_product.mp hij).1
    have hj := mem_range.mp (mem_product.mp hij).2
    exact ⟨affineHole_card i j,affineHole_subset_ground m i j hi hj⟩
  · intro A hA B hB hne
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hA
    obtain ⟨⟨k,l⟩,_,rfl⟩ := mem_image.mp hB
    apply affine_holes_linear i j k l
    intro he
    cases he
    exact hne rfl

end LinearQuartets
