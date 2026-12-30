module

public import CommonOutgroup.Witness

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

open scoped Classical
variable {V C : Type*} {a r : ℕ}

theorem count_region [Fintype V] [DecidableEq V] (H : Hierarchy V) (A Z : Finset (Taxon V))
    (hzone : ∀ x y z, (x,y,z) ∈ shown H → (x ∈ A ∨ y ∈ A) → z ∉ A ∧ z ∈ Z) :
    (shown H).card ≤ A.card * (A.card - 1) * Z.card +
      3 * (univ \ A).card ^ 2 * Fintype.card (Taxon V) := by
  let B := univ \ A
  let T : Finset (Taxon V) := univ
  let X₀ := (A.offDiag ×ˢ Z).image (fun p => (p.1.1, p.1.2, p.2))
  let X₁ := B ×ˢ (B ×ˢ T)
  let X₂ := B ×ˢ (T ×ˢ B)
  let X₃ := T ×ˢ (B ×ˢ B)
  have sub : shown H ⊆ X₀ ∪ X₁ ∪ X₂ ∪ X₃ := by
    rintro ⟨x,y,z⟩ ht
    have hz := hzone x y z ht
    simp only [mem_union]
    by_cases hx : x ∈ A
    · obtain ⟨hnz,hz'⟩ := hz (Or.inl hx)
      by_cases hy : y ∈ A
      · exact .inl (.inl (.inl (mem_image.mpr ⟨((x,y),z),
          mem_product.mpr ⟨mem_offDiag.mpr ⟨hx,hy,(mem_shown.mp ht).1⟩,hz'⟩,rfl⟩)))
      · exact .inr (by simp [X₃, T, B, hy, hnz])
    · by_cases hy : y ∈ A
      · exact .inl (.inr (by simp [X₂, T, B, hx, (hz (Or.inr hy)).1]))
      · exact .inl (.inl (.inr (by simp [X₁, T, B, hx, hy])))
  calc
    _ ≤ (X₀ ∪ X₁ ∪ X₂ ∪ X₃).card := card_le_card sub
    _ ≤ (A.offDiag ×ˢ Z).card + X₁.card + X₂.card + X₃.card := by
      have h₀ : X₀.card ≤ (A.offDiag ×ˢ Z).card := card_image_le
      exact (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right
          ((card_union_le _ _).trans (Nat.add_le_add_right h₀ _)) _)) _)
    _ = _ := by
      simp [X₃, X₂, X₁, T, B, offDiag_card, Nat.mul_sub_one]
      ring

theorem anchor_count (V C : Type*) (a r : ℕ) : (anchors V C a r).card = a := by
  rw [anchors, card_image_of_injective _ (by intro i j h; simpa [anchor] using h)]
  simp

variable [Fintype V] [Fintype C]

theorem leaf_count (V C : Type*) [Fintype V] [Fintype C] (a r : ℕ) :
    Fintype.card (Leaf V C a r) = a + ordinary V C r := by
  simp [ordinary, Leaf, Parts, Taxon]
  omega

theorem outgroup_count (G : Graph V C) (S : Finset (Option V)) (a r : ℕ) :
    ((block univ ∪ marks V a r (colors G S)) : Finset (Leaf V C a r)).card ≤
      Fintype.card V + 1 + r * cost G S := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply card_image_le.trans
    simp
  · apply card_image_le.trans
    simp [cost, mul_comm]

theorem residual_bound {b : ℕ} (ha : 6 * b ^ 2 + 2 ≤ a) :
    3 * b ^ 2 * (a + b) ≤ a * (a - 1) := by
  have hba : b ≤ a := by nlinarith
  calc
    _ ≤ 3 * b ^ 2 * (a + a) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hba _)
    _ = a * (6 * b ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem witness_upper (G : Graph V C) (S : Finset (Option V))
    (ha : 6 * (ordinary V C r) ^ 2 + 2 ≤ a) :
    (shown (realize G S a r)).card ≤
      a * (a - 1) * (Fintype.card V + 2) + scale a r * cost G S := by
  let A := anchors V C a r
  let Z : Finset (Leaf V C a r) := block univ ∪ marks V a r (colors G S)
  have hA : A.card = a := anchor_count _ _ _ _
  have hT : Fintype.card (Taxon (Parts V C a r)) = a + ordinary V C r :=
    leaf_count _ _ _ _
  have hB : (univ \ A).card = ordinary V C r := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hA, hT, Nat.add_sub_cancel_left]
  have hb := count_region (realize G S a r) A Z (by
    intro x y z h hx
    obtain ⟨U,hU,hx',hy',hz⟩ := (mem_shown.mp h).2
    have hsub : core G S a r ⊆ U := hx.elim
      (anchor_region hU hx') (anchor_region hU hy')
    exact ⟨fun f => hz (hsub (mem_union.mpr (.inl (mem_union.mpr (.inl f))))),
      outside_core (fun h => hz (hsub h))⟩)
  rw [hA,hB,hT] at hb
  refine hb.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ (outgroup_count G S a r))
    (residual_bound ha)).trans ?_)
  unfold scale
  exact le_of_eq (by ring)

end

end CommonOutgroup
