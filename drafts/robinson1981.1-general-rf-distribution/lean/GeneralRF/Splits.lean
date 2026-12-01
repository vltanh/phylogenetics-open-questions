module

public import GeneralRF.Defs

@[expose] public section

namespace GeneralRF

open scoped BigOperators symmDiff
open Finset Polynomial

variable {α : Type*} [DecidableEq α]

theorem laminar_comm (A B : Finset α) : Laminar A B ↔ Laminar B A := by
  simp only [Laminar, disjoint_comm]
  tauto

theorem compatible_mono {F G : Finset (Finset α)} (h : F ⊆ G)
    (hc : Compatible G) : Compatible F := by
  intro A hA B hB
  exact hc A (h hA) B (h hB)

theorem mem_clusterUniverse {U A : Finset α} :
    A ∈ clusterUniverse U ↔ A ⊆ U ∧ A.Nonempty := by
  simp [clusterUniverse]

theorem mem_allFamilies {U : Finset α} {F : Finset (Finset α)} :
    F ∈ allFamilies U ↔ F ⊆ clusterUniverse U ∧ Compatible F := by
  classical
  simp [allFamilies]

theorem mem_coreFamilies {U : Finset α} {F : Finset (Finset α)} :
    F ∈ coreFamilies U ↔
      F ⊆ clusterUniverse U ∧ Compatible F ∧ Disjoint F (trivialSplits U) := by
  classical
  simp [coreFamilies]

theorem trivial_subset (U : Finset α) (hU : U.Nonempty) :
    trivialSplits U ⊆ clusterUniverse U := by
  intro A hA
  rcases mem_insert.mp hA with rfl | hA
  · exact mem_clusterUniverse.mpr ⟨Subset.rfl, hU⟩
  · rcases mem_image.mp hA with ⟨x, hx, rfl⟩
    exact mem_clusterUniverse.mpr ⟨singleton_subset_iff.mpr hx, singleton_nonempty x⟩

theorem trivial_universal {U A D : Finset α} (hA : A ∈ clusterUniverse U)
    (hD : D ∈ trivialSplits U) : Laminar A D := by
  rcases mem_insert.mp hD with rfl | hD
  · exact Or.inr (Or.inl (mem_clusterUniverse.mp hA).1)
  · rcases mem_image.mp hD with ⟨x, _, rfl⟩
    by_cases hx : x ∈ A
    · exact Or.inr (Or.inr (singleton_subset_iff.mpr hx))
    · exact Or.inl (disjoint_singleton_right.mpr hx)

theorem trivial_card (U : Finset α) (hU : 2 ≤ U.card) :
    (trivialSplits U).card = U.card + 1 := by
  have hnot : U ∉ U.image (fun x => ({x} : Finset α)) := by
    intro h
    rcases mem_image.mp h with ⟨x, _, hx⟩
    have hc := congrArg Finset.card hx
    simp only [card_singleton] at hc
    omega
  have hinj : Set.InjOn (fun x : α => ({x} : Finset α)) (↑U : Set α) := by
    intro x _ y _ h
    simpa using h
  simp [trivialSplits, hnot, card_image_of_injOn hinj]

theorem union_sdiff_trivial {D A K : Finset α} (hA : Disjoint A D) (hK : K ⊆ D) :
    (A ∪ K) \ D = A := by
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hxA | hxK, hxD⟩
    · exact hxA
    · exact (hxD (hK hxK)).elim
  · intro hxA
    exact ⟨Or.inl hxA, fun hxD => disjoint_left.mp hA hxA hxD⟩

theorem union_inter_trivial {D A K : Finset α} (hA : Disjoint A D) (hK : K ⊆ D) :
    (A ∪ K) ∩ D = K := by
  ext x
  have h : x ∈ A → x ∉ D := fun hx => fun hd => disjoint_left.mp hA hx hd
  simp only [mem_inter, mem_union]
  aesop

theorem trivial_extension_injective (D : Finset α) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, Disjoint A D) :
    Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ p.2)
      (↑(F ×ˢ D.powerset) : Set (Finset α × Finset α)) := by
  intro a ha b hb hab
  rcases mem_product.mp ha with ⟨ha₁, ha₂⟩
  rcases mem_product.mp hb with ⟨hb₁, hb₂⟩
  have hfirst := congrArg (fun S : Finset α => S \ D) hab
  have hsecond := congrArg (fun S : Finset α => S ∩ D) hab
  rw [union_sdiff_trivial (hF _ ha₁) (mem_powerset.mp ha₂),
    union_sdiff_trivial (hF _ hb₁) (mem_powerset.mp hb₂)] at hfirst
  rw [union_inter_trivial (hF _ ha₁) (mem_powerset.mp ha₂),
    union_inter_trivial (hF _ hb₁) (mem_powerset.mp hb₂)] at hsecond
  exact Prod.ext hfirst hsecond

/-- The canonical split space is exactly its nontrivial part times the free trivial choices. -/
theorem allFamilies_product (U : Finset α) (hU : U.Nonempty) :
    allFamilies U = extendFamily (trivialSplits U) (coreFamilies U) := by
  classical
  ext F
  constructor
  · intro hF
    rcases mem_allFamilies.mp hF with ⟨hb, hc⟩
    have hd : Disjoint (F \ trivialSplits U) (trivialSplits U) := by
      apply disjoint_left.mpr
      intro A hA hD
      exact (mem_sdiff.mp hA).2 hD
    have hcore : F \ trivialSplits U ∈ coreFamilies U :=
      mem_coreFamilies.mpr ⟨Subset.trans sdiff_subset hb,
        compatible_mono sdiff_subset hc, hd⟩
    apply mem_image.mpr
    refine ⟨(F \ trivialSplits U, F ∩ trivialSplits U),
      mem_product.mpr ⟨hcore, mem_powerset.mpr inter_subset_right⟩, ?_⟩
    ext A
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · intro hF
    rcases mem_image.mp hF with ⟨⟨A, K⟩, hp, rfl⟩
    rcases mem_product.mp hp with ⟨hA, hK⟩
    rcases mem_coreFamilies.mp hA with ⟨hb, hc, _⟩
    have hk : K ⊆ trivialSplits U := mem_powerset.mp hK
    have hkb : K ⊆ clusterUniverse U := Subset.trans hk (trivial_subset U hU)
    apply mem_allFamilies.mpr
    refine ⟨union_subset hb hkb, ?_⟩
    intro C hC D hD
    rcases mem_union.mp hC with hC | hC <;> rcases mem_union.mp hD with hD | hD
    · exact hc C hC D hD
    · exact trivial_universal (hb hC) (hk hD)
    · exact (laminar_comm C D).mpr (trivial_universal (hb hD) (hk hC))
    · exact trivial_universal (hkb hC) (hk hD)

/-- This is the isometry assertion; no cardinality or counting premise is assumed. -/
theorem splitDistance_product {D A B K L : Finset α}
    (hA : Disjoint A D) (hB : Disjoint B D) (hK : K ⊆ D) (hL : L ⊆ D) :
    splitDistance (A ∪ K) (B ∪ L) = splitDistance A B + splitDistance K L := by
  have hs : (A ∪ K) ∆ (B ∪ L) = (A ∆ B) ∪ (K ∆ L) := by
    ext x
    by_cases hx : x ∈ D
    · have hxa : x ∉ A := fun h => disjoint_left.mp hA h hx
      have hxb : x ∉ B := fun h => disjoint_left.mp hB h hx
      simp [mem_symmDiff, hxa, hxb]
    · have hxk : x ∉ K := fun h => hx (hK h)
      have hxl : x ∉ L := fun h => hx (hL h)
      simp [mem_symmDiff, hxk, hxl]
  have hd : Disjoint (A ∆ B) (K ∆ L) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hxD : x ∉ D := by
      rcases mem_symmDiff.mp hx with h | h
      · exact fun hd => disjoint_left.mp hA h.1 hd
      · exact fun hd => disjoint_left.mp hB h.1 hd
    rcases mem_symmDiff.mp hy with h | h
    · exact hxD (hK h.1)
    · exact hxD (hL h.1)
  exact (congrArg Finset.card hs).trans (card_union_of_disjoint hd)

theorem powerset_distance_polynomial (D R : Finset α) (hR : R ⊆ D) :
    (∑ S ∈ D.powerset, (X : Poly) ^ splitDistance R S) = (1 + X) ^ D.card := by
  have hclosed : ∀ S ∈ D.powerset, R ∆ S ∈ D.powerset := by
    intro S hS
    apply mem_powerset.mpr
    exact Subset.trans symmDiff_subset_union (union_subset hR (mem_powerset.mp hS))
  calc
    (∑ S ∈ D.powerset, (X : Poly) ^ splitDistance R S) =
        ∑ S ∈ D.powerset, (X : Poly) ^ S.card := by
      apply sum_bij' (fun S _ => R ∆ S) (fun S _ => R ∆ S)
        hclosed hclosed
      · intro S _
        exact symmDiff_symmDiff_cancel_left R S
      · intro S _
        exact symmDiff_symmDiff_cancel_left R S
      · intro S _
        rfl
    _ = (1 + X) ^ D.card := by
      simpa using (prod_one_add (f := fun _ : α => (X : Poly)) D).symm

theorem extension_distance_polynomial (D : Finset α) (F : Finset (Finset α))
    (A K : Finset α) (hF : ∀ B ∈ F, Disjoint B D)
    (hA : Disjoint A D) (hK : K ⊆ D) :
    distancePolynomial (extendFamily D F) (A ∪ K) =
      distancePolynomial F A * (1 + X) ^ D.card := by
  classical
  unfold distancePolynomial extendFamily
  rw [sum_image (trivial_extension_injective D F hF), sum_product]
  have hstep : ∀ B ∈ F,
      (∑ L ∈ D.powerset, (X : Poly) ^ splitDistance (A ∪ K) (B ∪ L)) =
        X ^ splitDistance A B * (1 + X) ^ D.card := by
    intro B hB
    calc
      (∑ L ∈ D.powerset, (X : Poly) ^ splitDistance (A ∪ K) (B ∪ L)) =
          ∑ L ∈ D.powerset, X ^ splitDistance A B * X ^ splitDistance K L := by
        apply sum_congr rfl
        intro L hL
        rw [splitDistance_product hA (hF B hB) hK (mem_powerset.mp hL), pow_add]
      _ = X ^ splitDistance A B * (1 + X) ^ D.card := by
        rw [← mul_sum, powerset_distance_polynomial D K hK]
  rw [sum_congr rfl hstep, sum_mul]

/-- Full RF distribution in the canonical model, for every compatible reference. -/
theorem general_rf_factor (U : Finset α) (hU : 2 ≤ U.card)
    (F : Finset (Finset α)) (hF : F ∈ allFamilies U) :
    distancePolynomial (allFamilies U) F =
      distancePolynomial (coreFamilies U) (F \ trivialSplits U) *
        (1 + X) ^ (U.card + 1) := by
  classical
  have hne : U.Nonempty := card_pos.mp (by omega)
  have hdecomp : (F \ trivialSplits U) ∪ (F ∩ trivialSplits U) = F := by
    ext A
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hdis : Disjoint (F \ trivialSplits U) (trivialSplits U) := by
    apply disjoint_left.mpr
    intro A hA hD
    exact (mem_sdiff.mp hA).2 hD
  calc
    distancePolynomial (allFamilies U) F =
        distancePolynomial (extendFamily (trivialSplits U) (coreFamilies U))
          ((F \ trivialSplits U) ∪ (F ∩ trivialSplits U)) := by
      rw [allFamilies_product U hne, hdecomp]
    _ = distancePolynomial (coreFamilies U) (F \ trivialSplits U) *
        (1 + X) ^ (trivialSplits U).card :=
      extension_distance_polynomial _ _ _ _
        (fun B hB => (mem_coreFamilies.mp hB).2.2) hdis inter_subset_right
    _ = _ := by rw [trivial_card U hU]

end GeneralRF
