import LCAWitness.Defs

namespace LCAWitness
open Finset
variable {α : Type*} [DecidableEq α]

theorem witness_mono {U A A' : Finset α} {B : Finset (Finset α)}
    (h : Witness U B A) (hAA' : A ⊆ A') (hA'U : A' ⊆ U) : Witness U B A' := by
  refine ⟨h.1.mono hAA', hA'U, ?_⟩
  intro D hD hsub
  exact h.2.2 D hD (hAA'.trans hsub)

theorem private_obstructions {U A : Finset α} {B : Finset (Finset α)}
    (h : MinimalWitness U B A) (hsize : 3 ≤ A.card) :
    ∃ f : {a // a ∈ A} → Finset α,
      (∀ a, f a ∈ B ∧ A.erase a.1 ⊆ f a ∧ a.1 ∉ f a) ∧
      Function.Injective f ∧
      (∀ a b, a ≠ b → Overlap (f a) (f b)) := by
  classical
  have obstruction (a : {a // a ∈ A}) :
      ∃ D, D ∈ B ∧ A.erase a.1 ⊆ D ∧ a.1 ∉ D := by
    have hn : (A.erase a.1).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem a.2]
      omega
    have existsD : ∃ D ∈ B, A.erase a.1 ⊆ D := by
      by_contra noD
      apply h.2 a.1 a.2
      refine ⟨hn, (erase_subset _ _).trans h.1.2.1, ?_⟩
      intro D hD hsub
      exact noD ⟨D, hD, hsub⟩
    obtain ⟨D, hD, hsub⟩ := existsD
    refine ⟨D, hD, hsub, ?_⟩
    intro ha
    apply h.1.2.2 D hD
    intro x hx
    by_cases heq : x = a.1
    · simpa [heq] using ha
    · exact hsub (mem_erase.mpr ⟨heq, hx⟩)
  choose f hf using obstruction
  have inj : Function.Injective f := by
    intro a b heq
    by_contra hne
    have hab : a.1 ≠ b.1 := by
      intro e
      exact hne (Subtype.ext e)
    have hamem : a.1 ∈ f b := (hf b).2.1 (mem_erase.mpr ⟨hab, a.2⟩)
    exact (hf a).2.2 (by simpa only [heq] using hamem)
  refine ⟨f, hf, inj, ?_⟩
  intro a b hne
  have hab : a.1 ≠ b.1 := by
    intro e
    exact hne (Subtype.ext e)
  have hbErase : b.1 ∈ A.erase a.1 := mem_erase.mpr ⟨hab.symm, b.2⟩
  have hthird : ((A.erase a.1).erase b.1).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hbErase, card_erase_of_mem a.2]
    omega
  obtain ⟨c, hc⟩ := hthird
  have hcA : c ∈ A.erase a.1 := (mem_erase.mp hc).2
  have hcB : c ∈ A.erase b.1 :=
    mem_erase.mpr ⟨(mem_erase.mp hc).1, (mem_erase.mp hcA).2⟩
  refine ⟨⟨c, mem_inter.mpr ⟨(hf a).2.1 hcA, (hf b).2.1 hcB⟩⟩, ?_, ?_⟩
  · intro sub
    exact (hf b).2.2 (sub ((hf a).2.1 hbErase))
  · intro sub
    exact (hf a).2.2 (sub ((hf b).2.1 (mem_erase.mpr ⟨hab, a.2⟩)))

theorem clique_card_le {B F : Finset (Finset α)}
    (hFB : F ⊆ B) (hF : PairwiseOverlap F) : F.card ≤ overlapNumber B := by
  classical
  unfold overlapNumber
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hFB, hF⟩)

theorem overlapNumber_mono {B C : Finset (Finset α)} (hBC : B ⊆ C) :
    overlapNumber B ≤ overlapNumber C := by
  classical
  unfold overlapNumber
  apply Finset.sup_le
  intro F hF
  have hFB := (mem_powerset.mp (mem_filter.mp hF).1).trans hBC
  exact Finset.le_sup (f := Finset.card)
    (mem_filter.mpr ⟨mem_powerset.mpr hFB, (mem_filter.mp hF).2⟩)

theorem minimal_witness_bound {U A : Finset α} {B : Finset (Finset α)}
    (h : MinimalWitness U B A) : A.card ≤ max 2 (overlapNumber B) := by
  classical
  by_cases hsmall : A.card ≤ 2
  · exact hsmall.trans (le_max_left _ _)
  have hsize : 3 ≤ A.card := by omega
  obtain ⟨f, hf, hinj, hpairs⟩ := private_obstructions h hsize
  let F := A.attach.image f
  have hFB : F ⊆ B := by
    intro D hD
    obtain ⟨a, _, rfl⟩ := mem_image.mp hD
    exact (hf a).1
  have hpair : PairwiseOverlap F := by
    intro D hD E hE hDE
    obtain ⟨a, _, rfl⟩ := mem_image.mp hD
    obtain ⟨b, _, rfl⟩ := mem_image.mp hE
    apply hpairs a b
    intro eq
    exact hDE (congrArg f eq)
  have hcard : F.card = A.card := by
    dsimp [F]
    rw [card_image_of_injective _ hinj, card_attach]
  have low := clique_card_le hFB hpair
  rw [hcard] at low
  exact low.trans (le_max_right _ _)

theorem exists_minimal_subwitness {U A : Finset α} {B : Finset (Finset α)}
    (h : Witness U B A) : ∃ W ⊆ A, MinimalWitness U B W := by
  classical
  let candidates := A.powerset.filter (Witness U B)
  have hn : candidates.Nonempty :=
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl A), h⟩⟩
  obtain ⟨W, hW, least⟩ := candidates.exists_min_image Finset.card hn
  have hWA : W ⊆ A := mem_powerset.mp (mem_filter.mp hW).1
  refine ⟨W, hWA, (mem_filter.mp hW).2, ?_⟩
  intro a ha hw
  have hc : W.erase a ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hWA), hw⟩
  have low := least _ hc
  rw [card_erase_of_mem ha] at low
  have pos := card_pos.mpr ⟨a, ha⟩
  omega

theorem exists_small_witness {U A : Finset α} {B : Finset (Finset α)}
    (h : Witness U B A) :
    ∃ W ⊆ A, Witness U B W ∧ W.card ≤ max 2 (overlapNumber B) := by
  obtain ⟨W, hWA, hW⟩ := exists_minimal_subwitness h
  exact ⟨W, hWA, hW.1, minimal_witness_bound hW⟩

theorem spectrum_interval {U : Finset α} {B : Finset (Finset α)} {m k : ℕ}
    (hm : MinimumSize U B m) :
    Spectrum U B k ↔ m ≤ k ∧ k ≤ U.card := by
  constructor
  · intro hk
    refine ⟨hm.2 k hk, ?_⟩
    obtain ⟨A, hA, hcard⟩ := hk
    simpa [hcard] using card_le_card hA.2.1
  · rintro ⟨hmk, hkU⟩
    obtain ⟨A, hA, hcard⟩ := hm.1
    have rem : k - m ≤ (U \ A).card := by
      rw [card_sdiff_of_subset hA.2.1, hcard]
      omega
    obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq rem
    have dis : Disjoint A T := by
      apply disjoint_left.mpr
      intro x hxA hxT
      exact (mem_sdiff.mp (hT hxT)).2 hxA
    refine ⟨A ∪ T, witness_mono hA (subset_union_left) ?_, ?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact hA.2.1 hx
      · exact (mem_sdiff.mp (hT hx)).1
    · rw [card_union_of_disjoint dis, hcard, hTcard]
      omega

theorem common_exact_size {ι : Type*} (U : ι → Finset α)
    (B : ι → Finset (Finset α)) (μ : ι → ℕ)
    (hμ : ∀ i, MinimumSize (U i) (B i) (μ i)) (k : ℕ) :
    (∀ i, Spectrum (U i) (B i) k) ↔
      (∀ i, μ i ≤ k) ∧ (∀ i, k ≤ (U i).card) := by
  constructor
  · intro h
    exact ⟨fun i => ((spectrum_interval (hμ i)).mp (h i)).1,
      fun i => ((spectrum_interval (hμ i)).mp (h i)).2⟩
  · rintro ⟨hlo, hhi⟩ i
    exact (spectrum_interval (hμ i)).mpr ⟨hlo i, hhi i⟩

theorem maximal_obstructions_preserve {U A : Finset α} {B : Finset (Finset α)} :
    Witness U (maximalObstructions B) A ↔ Witness U B A := by
  classical
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    intro D hD hAD
    let supers := B.filter (fun E => D ⊆ E)
    have hn : supers.Nonempty := ⟨D, mem_filter.mpr ⟨hD, Subset.refl D⟩⟩
    obtain ⟨E, hE, greatest⟩ := supers.exists_max_image Finset.card hn
    have hEB : E ∈ B := (mem_filter.mp hE).1
    have hDE : D ⊆ E := (mem_filter.mp hE).2
    have hmax : E ∈ maximalObstructions B := by
      apply mem_filter.mpr
      refine ⟨hEB, ?_⟩
      intro F hFB hEF
      have hFs : F ∈ supers := mem_filter.mpr ⟨hFB, hDE.trans hEF⟩
      exact (eq_of_subset_of_card_le hEF (greatest F hFs)).symm
    exact h.2.2 E hmax (hAD.trans hDE)
  · intro h
    exact ⟨h.1, h.2.1, fun D hD => h.2.2 D (mem_filter.mp hD).1⟩

theorem restricted_obstructions_preserve {U A : Finset α} {B : Finset (Finset α)} :
    Witness U (B.image (fun D => U ∩ D)) A ↔ Witness U B A := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    intro D hD hAD
    apply h.2.2 (U ∩ D) (mem_image.mpr ⟨D, hD, rfl⟩)
    intro a ha
    exact mem_inter.mpr ⟨h.2.1 ha, hAD ha⟩
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    intro E hE hAE
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hE
    apply h.2.2 D hD
    intro a ha
    exact (mem_inter.mp (hAE ha)).2

theorem reduced_obstructions_preserve {U A : Finset α} {B : Finset (Finset α)} :
    Witness U (maximalObstructions (B.image (fun D => U ∩ D))) A ↔ Witness U B A := by
  rw [maximal_obstructions_preserve, restricted_obstructions_preserve]

end LCAWitness
