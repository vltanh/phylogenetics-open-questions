module

public import SparseSeptet.FullDefs

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0

namespace SparseSeptet

theorem finite_min_mem (S : Finset ℚ) (hS : S.Nonempty) : finiteMin S ∈ S := by
  rw [finiteMin, dite_eq_left hS]
  exact Finset.min'_mem S hS

theorem finite_min_le (S : Finset ℚ) (v : ℚ) (hv : v ∈ S) : finiteMin S ≤ v := by
  have hS : S.Nonempty := ⟨v,hv⟩
  rw [finiteMin, dite_eq_left hS]
  exact Finset.min'_le S v hv

theorem right_minimum_le {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T D E : Finset α)
    (hDE : D ⊆ E) (hD : D.card = 4) : rightMinimum f T E ≤ f T D := by
  apply finite_min_le
  exact Finset.mem_image.mpr ⟨D, Finset.mem_powersetCard.mpr ⟨hDE,hD⟩, rfl⟩

theorem right_minimum_witness {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T E : Finset α) (hE : 4 ≤ E.card) :
    ∃ D, D ⊆ E ∧ D.card = 4 ∧ rightMinimum f T E = f T D := by
  have hn : (E.powersetCard 4).Nonempty := Finset.powersetCard_nonempty.mpr hE
  obtain ⟨D,hD,hval⟩ := Finset.mem_image.mp
    (finite_min_mem ((E.powersetCard 4).image (f T)) (hn.image (f T)))
  exact ⟨D,(Finset.mem_powersetCard.mp hD).1,
    (Finset.mem_powersetCard.mp hD).2,hval.symm⟩

theorem right_minimum_nonnegative {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (T E : Finset α)
    (hE : 4 ≤ E.card) : 0 ≤ rightMinimum f T E := by
  obtain ⟨D,hDE,hD,hval⟩ := right_minimum_witness f T E hE
  rw [hval]
  exact hf T D

theorem extension_gap_nonnegative {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (T D : Finset α) (x : α) (hD : D.card = 4) :
    0 ≤ extensionGap f T D x := by
  have h := right_minimum_le f T D (insert x D) (Finset.subset_insert x D) hD
  dsimp [extensionGap]
  linarith

theorem gap_mem_full {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B T D : Finset α) (x : α)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hxA : x ∈ A) (hxT : x ∉ T) : extensionGap f T D x ∈ fullGaps f A B := by
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTA,hT⟩, ?_⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨D, Finset.mem_powersetCard.mpr ⟨hDB,hD⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxA,hxT⟩, rfl⟩

theorem positive_full_gap {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (A B T D : Finset α) (x : α)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hxA : x ∈ A) (hxT : x ∉ T) (hpos : 0 < balancedWeight f A B) :
    rightMinimum f T (insert x D) < f T D := by
  have h := lt_of_lt_of_le hpos
    (finite_min_le (fullGaps f A B) (extensionGap f T D x)
      (gap_mem_full f A B T D x hTA hT hDB hD hxA hxT))
  dsimp [extensionGap] at h
  linarith

/-- A positive full split forces every cross-side septet used as a certificate
    to have positive weight, so zero dictionary entries can be skipped. -/
theorem positive_certificate_weight {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (A B T D : Finset α) (hA : 4 ≤ A.card)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hpos : 0 < balancedWeight f A B) : 0 < f T D := by
  have hn : (A \ T).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hTA, hT]
    omega)
  obtain ⟨x,hx⟩ := hn
  have hg := positive_full_gap f A B T D x hTA hT hDB hD
    (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2 hpos
  have hE : 4 ≤ (insert x D).card := by
    have h := Finset.card_le_card (Finset.subset_insert x D)
    omega
  exact lt_of_le_of_lt (right_minimum_nonnegative f hf T (insert x D) hE) hg

/-- The decoder is exact for any triple on one side and any minimizing
    quadruple on the other side of a positive balanced full split. -/
theorem full_split_decoder {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U A B T D : Finset α)
    (hAB : Disjoint A B) (hU : A ∪ B = U)
    (hTA : T ⊆ A) (hT : T.card = 3) (hDB : D ⊆ B) (hD : D.card = 4)
    (hmin : ∀ E, E ⊆ B → E.card = 4 → f T D ≤ f T E)
    (hpos : 0 < balancedWeight f A B) : decodeSide f U T D = A := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with hxT | hxnew
    · exact hTA hxT
    · obtain ⟨hxoutside,hless⟩ := Finset.mem_filter.mp hxnew
      have hxU := (Finset.mem_sdiff.mp hxoutside).1
      have hxAB : x ∈ A ∪ B := by simpa [hU] using hxU
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact hxA
      · have hEB : insert x D ⊆ B := Finset.insert_subset hxB hDB
        have hE : 4 ≤ (insert x D).card := by
          have h := Finset.card_le_card (Finset.subset_insert x D)
          omega
        obtain ⟨E,hEE,hE4,hval⟩ := right_minimum_witness f T (insert x D) hE
        have hbound := hmin E (hEE.trans hEB) hE4
        rw [hval] at hless
        exact False.elim ((not_lt_of_ge hbound) hless)
  · intro hxA
    apply Finset.mem_union.mpr
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    · right
      apply Finset.mem_filter.mpr
      have hxB : x ∉ B := Finset.disjoint_left.mp hAB hxA
      have hxD : x ∉ D := fun h => hxB (hDB h)
      have hxU : x ∈ U := by
        rw [← hU]
        exact Finset.mem_union_left B hxA
      refine ⟨Finset.mem_sdiff.mpr ⟨hxU, ?_⟩,
        positive_full_gap f A B T D x hTA hT hDB hD hxA hxT hpos⟩
      simpa only [Finset.mem_union, not_or] using And.intro hxT hxD

theorem mem_full_certificates {α : Type*} [DecidableEq α]
    (U T D : Finset α) (r : α) (hrU : r ∈ U) :
    (T,D) ∈ fullCertificates U r ↔
      T ⊆ U ∧ T.card = 3 ∧ r ∈ T ∧ D ⊆ U \ T ∧ D.card = 4 := by
  constructor
  · intro hc
    obtain ⟨P,hP,himage⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨E,hE,heq⟩ := Finset.mem_image.mp himage
    have hT : insert r P = T := congrArg Prod.fst heq
    have hD : E = D := congrArg Prod.snd heq
    obtain ⟨hPU,hP2⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨hEU,hE4⟩ := Finset.mem_powersetCard.mp hE
    have hrP : r ∉ P := fun h => (Finset.mem_erase.mp (hPU h)).1 rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [← hT]
      exact Finset.insert_subset hrU (hPU.trans (Finset.erase_subset r U))
    · rw [← hT, Finset.card_insert_of_notMem hrP, hP2]
    · rw [← hT]
      simp
    · simpa [hT,hD] using hEU
    · simpa [hD] using hE4
  · rintro ⟨hTU,hT3,hrT,hDU,hD4⟩
    have hP : T.erase r ⊆ U.erase r := Finset.erase_subset_erase r hTU
    have hP2 : (T.erase r).card = 2 := by
      rw [Finset.card_erase_of_mem hrT, hT3]
    apply Finset.mem_biUnion.mpr
    refine ⟨T.erase r, Finset.mem_powersetCard.mpr ⟨hP,hP2⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨D, ?_, ?_⟩
    · simpa only [Finset.insert_erase hrT] using
        Finset.mem_powersetCard.mpr ⟨hDU,hD4⟩
    · simp only [Finset.insert_erase hrT]

theorem full_certificate_exists {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U A : Finset α) (r : α) (hAU : A ⊆ U) (hrA : r ∈ A)
    (hA : 4 ≤ A.card) (hB : 4 ≤ (U \ A).card)
    (hpos : 0 < balancedWeight f A (U \ A)) :
    ∃ c ∈ fullCertificates U r, 0 < f c.1 c.2 ∧ decodeSide f U c.1 c.2 = A := by
  have htwo : 2 ≤ (A.erase r).card := by
    rw [Finset.card_erase_of_mem hrA]
    omega
  obtain ⟨P,hPA,hP2⟩ := Finset.exists_subset_card_eq htwo
  have hrP : r ∉ P := fun h => (Finset.mem_erase.mp (hPA h)).1 rfl
  have hPA' : P ⊆ A := hPA.trans (Finset.erase_subset r A)
  have hTA : insert r P ⊆ A := Finset.insert_subset hrA hPA'
  have hT3 : (insert r P).card = 3 := by
    rw [Finset.card_insert_of_notMem hrP, hP2]
  obtain ⟨D,hDB,hD4,hval⟩ := right_minimum_witness f (insert r P) (U \ A) hB
  have hmin : ∀ E, E ⊆ U \ A → E.card = 4 → f (insert r P) D ≤ f (insert r P) E := by
    intro E hEB hE4
    rw [← hval]
    exact right_minimum_le f (insert r P) E (U \ A) hEB hE4
  have hPU : P ⊆ U.erase r := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hPA hx)).1, hAU (hPA' hx)⟩
  have hDU : D ⊆ U \ insert r P := by
    intro x hx
    have hh := Finset.mem_sdiff.mp (hDB hx)
    exact Finset.mem_sdiff.mpr ⟨hh.1, fun h => hh.2 (hTA h)⟩
  have hc : (insert r P, D) ∈ fullCertificates U r := by
    apply Finset.mem_biUnion.mpr
    refine ⟨P, Finset.mem_powersetCard.mpr ⟨hPU,hP2⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨D, Finset.mem_powersetCard.mpr ⟨hDU,hD4⟩, rfl⟩
  have hAB : Disjoint A (U \ A) := Finset.disjoint_left.mpr (by
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp hxB).2 hxA)
  refine ⟨(insert r P,D),hc,
    positive_certificate_weight f hf A (U \ A) (insert r P) D hA hTA hT3 hDB hD4 hpos,
    ?_⟩
  exact full_split_decoder f U A (U \ A) (insert r P) D hAB
    (Finset.union_sdiff_of_subset hAU) hTA hT3 hDB hD4 hmin hpos

theorem full_certificate_count {α : Type*} [DecidableEq α]
    (U : Finset α) (r : α) (hr : r ∈ U) :
    (fullCertificates U r).card ≤ (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  calc
    (fullCertificates U r).card ≤
        ((U.erase r).powersetCard 2).sum (fun P =>
          (((U \ insert r P).powersetCard 4).image (fun D => (insert r P,D))).card) :=
      Finset.card_biUnion_le
    _ ≤ ((U.erase r).powersetCard 2).sum
        (fun P => ((U \ insert r P).powersetCard 4).card) := by
      apply Finset.sum_le_sum
      intro P hP
      exact Finset.card_image_le
    _ = ((U.erase r).powersetCard 2).sum (fun _ => (U.card - 3).choose 4) := by
      apply Finset.sum_congr rfl
      intro P hP
      obtain ⟨hPU,hP2⟩ := Finset.mem_powersetCard.mp hP
      have hrP : r ∉ P := fun h => (Finset.mem_erase.mp (hPU h)).1 rfl
      have hTU : insert r P ⊆ U :=
        Finset.insert_subset hr (hPU.trans (Finset.erase_subset r U))
      have hT3 : (insert r P).card = 3 := by
        rw [Finset.card_insert_of_notMem hrP, hP2]
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTU, hT3]
    _ = (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
      simp [Finset.card_powersetCard, Finset.card_erase_of_mem hr]

theorem positive_balanced_covered {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (U : Finset α) (r : α) :
    positiveBalancedSides f U r ⊆
      (positiveFullCertificates f U r).image (fun c => decodeSide f U c.1 c.2) := by
  intro A hA
  obtain ⟨hAU,hrA,hcardA,hcardB,hpos⟩ := Finset.mem_filter.mp hA
  obtain ⟨c,hc,hfc,hdecode⟩ := full_certificate_exists f hf U A r
    (Finset.mem_powerset.mp hAU) hrA hcardA hcardB hpos
  exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hfc⟩,hdecode⟩

theorem positive_full_count_sparse {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D) (U : Finset α) (r : α) :
    (positiveBalancedSides f U r).card ≤ (positiveFullCertificates f U r).card := by
  exact (Finset.card_le_card (positive_balanced_covered f hf U r)).trans
    Finset.card_image_le

/-- Polynomial output bound for the entire balanced full-split phase,
    not merely for the local seven-taxon table. -/
theorem positive_full_count {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (hf : ∀ T D, 0 ≤ f T D)
    (U : Finset α) (r : α) (hr : r ∈ U) :
    (positiveBalancedSides f U r).card ≤
      (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  calc
    (positiveBalancedSides f U r).card ≤
        (positiveFullCertificates f U r).card := positive_full_count_sparse f hf U r
    _ ≤ (fullCertificates U r).card := Finset.card_filter_le _ _
    _ ≤ (U.card - 1).choose 2 * (U.card - 3).choose 4 := full_certificate_count U r hr

theorem positive_certificate_count {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    (positiveFullCertificates f U r).card ≤
      (U.card - 1).choose 2 * (U.card - 3).choose 4 := by
  exact (Finset.card_filter_le _ _).trans (full_certificate_count U r hr)

theorem full_decode_probe_budget {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    decodeProbeBudget U.card (positiveFullCertificates f U r).card ≤
      5 * U.card * ((U.card - 1).choose 2 * (U.card - 3).choose 4) := by
  exact Nat.mul_le_mul_left _ (positive_certificate_count f U r hr)

theorem full_verification_probe_budget {α : Type*} [DecidableEq α]
    (f : SeptetTable α) (U : Finset α) (r : α) (hr : r ∈ U) :
    verificationProbeBudget U.card (positiveFullCertificates f U r).card ≤
      48 * (U.card.choose 4) ^ 2 *
        ((U.card - 1).choose 2 * (U.card - 3).choose 4) := by
  exact Nat.mul_le_mul_left _ (positive_certificate_count f U r hr)

end SparseSeptet
