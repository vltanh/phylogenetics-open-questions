module

public import LinkedFeatures.Proof

@[expose] public section

open scoped BigOperators

namespace LinkedFeatures

private theorem prod_monomial {ι : Type*} (s : Finset ι) (degree : ι → ℕ) (w : ι → ℝ) :
    (∏ i ∈ s, Polynomial.monomial (degree i) (w i)) =
      Polynomial.monomial (∑ i ∈ s, degree i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Polynomial.monomial_mul_monomial, Finset.sum_insert hi,
      Finset.prod_insert hi]

private abbrev Blocks {α : Type*} [DecidableEq α] (S : Finset α) :=
  ↥(S.powerset.filter Finset.Nonempty)

private def blockUnion {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    (g : Fin j → Blocks S) : Finset α :=
  Finset.univ.biUnion (fun i => (g i).val)

private def totalRank {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    (g : Fin j → Blocks S) : ℕ :=
  ∑ i, (g i).val.card

private def orderedWeight {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    (w : Finset α → ℝ) (g : Fin j → Blocks S) : ℝ :=
  ∏ i, w (g i).val

private theorem blockSubset {α : Type*} [DecidableEq α] {S : Finset α}
    (B : Blocks S) : B.val ⊆ S :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp B.property).1

private theorem blockNonempty {α : Type*} [DecidableEq α] {S : Finset α}
    (B : Blocks S) : B.val.Nonempty :=
  (Finset.mem_filter.mp B.property).2

private theorem union_le {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    (g : Fin j → Blocks S) : blockUnion g ⊆ S := by
  intro x hx
  obtain ⟨ind, _, hm⟩ := Finset.mem_biUnion.mp hx
  exact blockSubset (g ind) hm

private theorem poly_as_sum {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    {S U : Finset α} (hU : U ⊆ S) :
    rankedSubsetPoly w U =
      ∑ B : Blocks S, if B.val ⊆ U then Polynomial.monomial B.val.card (w B.val) else 0 := by
  classical
  unfold rankedSubsetPoly
  have hsubset : U.powerset.filter Finset.Nonempty =
      (S.powerset.filter Finset.Nonempty).filter (fun B => B ⊆ U) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨⟨h.1.trans hU, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [hsubset, Finset.sum_filter]
  exact (Finset.sum_attach _ _).symm

private theorem polynomial_rank {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    {U S : Finset α} (hU : U ⊆ S) (j d : ℕ) :
    ((rankedSubsetPoly w U) ^ j).coeff d =
      ∑ g : Fin j → Blocks S,
        if blockUnion g ⊆ U ∧ totalRank g = d then orderedWeight w g else 0 := by
  classical
  rw [poly_as_sum w hU, Fintype.sum_pow, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro g _
  have hUnion : blockUnion g ⊆ U ↔ ∀ i, (g i).val ⊆ U := by
    simp [blockUnion]
  by_cases hall : ∀ i, (g i).val ⊆ U
  · have hu := hUnion.mpr hall
    simp only [hall, ite_eq_left, hu, true_and, prod_monomial,
      Polynomial.coeff_monomial_apply, totalRank, orderedWeight]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hz : (∏ q : Fin j,
        if (g q).val ⊆ U then Polynomial.monomial (g q).val.card (w (g q).val) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [hz, Polynomial.coeff_zero]
    have hn : ¬blockUnion g ⊆ U := fun h => hi (hUnion.mp h i)
    simp [hn]

private theorem signed_supersets {α : Type*} [DecidableEq α] {D S : Finset α}
    (hD : D ⊆ S) :
    (∑ U ∈ S.powerset.filter (fun U => D ⊆ U), (-1 : ℝ) ^ (S.card - U.card)) =
      if D = S then 1 else 0 := by
  classical
  have heq : (∑ U ∈ S.powerset.filter (fun U => D ⊆ U), (-1 : ℝ) ^ (S.card - U.card)) =
      ∑ T ∈ (S \ D).powerset, (-1 : ℝ) ^ T.card := by
    refine Finset.sum_bij (fun U _ => S \ U) ?_ ?_ ?_ ?_
    · intro U hU
      apply Finset.mem_powerset.mpr
      intro a ha
      obtain ⟨hS, hnot⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨hS, fun hD => hnot ((Finset.mem_filter.mp hU).2 hD)⟩
    · intro U hU V hV h
      apply_fun (S \ ·) at h
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1),
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1)] at h
      exact h
    · intro T hT
      have h := Finset.mem_powerset.mp hT
      refine ⟨S \ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
        Finset.sdiff_sdiff_eq_self (h.trans Finset.sdiff_subset)⟩
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨hD ha, fun hT => (Finset.mem_sdiff.mp (h hT)).2 ha⟩
    · intro U hU
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)]
  rw [heq]
  have hz := Finset.sum_powerset_neg_one_pow_card (x := S \ D)
  have hz' : (∑ T ∈ (S \ D).powerset, (-1 : ℝ) ^ T.card) =
      (if S \ D = ∅ then (1 : ℝ) else 0) := by exact_mod_cast hz
  rw [hz']
  simp only [Finset.sdiff_eq_empty_iff_subset]
  by_cases h : D = S
  · simp [h]
  · have hn : ¬S ⊆ D := fun h' => h (Finset.Subset.antisymm hD h')
    simp [h, hn]

private def exactAssignments {α : Type*} [DecidableEq α] (S : Finset α) (j : ℕ) :
    Finset (Fin j → Blocks S) := by
  classical
  exact Finset.univ.filter (fun g => blockUnion g = S ∧ totalRank g = S.card)

private theorem coefficient_cancellation {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S : Finset α) (j : ℕ) :
    (∑ U ∈ S.powerset, (-1 : ℝ) ^ (S.card - U.card) *
      ((rankedSubsetPoly w U) ^ j).coeff S.card) =
      ∑ g ∈ exactAssignments S j, orderedWeight w g := by
  classical
  calc
    _ = ∑ U ∈ S.powerset, ∑ g : Fin j → Blocks S,
        (-1 : ℝ) ^ (S.card - U.card) *
          (if blockUnion g ⊆ U ∧ totalRank g = S.card then orderedWeight w g else 0) := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [polynomial_rank w (Finset.mem_powerset.mp hU) j S.card, Finset.mul_sum]
    _ = ∑ g : Fin j → Blocks S, ∑ U ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - U.card) *
          (if blockUnion g ⊆ U ∧ totalRank g = S.card then orderedWeight w g else 0) :=
      Finset.sum_comm
    _ = _ := by
      unfold exactAssignments
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hrank : totalRank g = S.card
      · set D := blockUnion g
        simp only [hrank, and_true]
        have hh (U : Finset α) :
            (-1 : ℝ) ^ (S.card - U.card) * (if D ⊆ U then orderedWeight w g else 0) =
              (if D ⊆ U then (-1 : ℝ) ^ (S.card - U.card) else 0) * orderedWeight w g := by
          by_cases h : D ⊆ U <;> simp [h]
        simp_rw [hh, ← Finset.sum_mul, ← Finset.sum_filter]
        rw [signed_supersets (union_le g)]
        by_cases he : blockUnion g = S <;> simp [D, he]
      · simp [hrank]

private def encodedPartition {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    (g : Fin j → Blocks S) : Finset (Finset α) := Finset.univ.image (fun i => (g i).val)

private theorem incidence_injective {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    {g : Fin j → Blocks S} (hc : blockUnion g = S) (hr : totalRank g = S.card) :
    Function.Injective (fun z : Σ i : Fin j, ↥(g i).val =>
      (⟨z.2.val, blockSubset (g z.1) z.2.property⟩ : ↥S)) := by
  classical
  let f (z : Σ i : Fin j, ↥(g i).val) : ↥S :=
    ⟨z.2.val, blockSubset (g z.1) z.2.property⟩
  have hs : Function.Surjective f := by
    intro x
    have hval : x.val ∈ blockUnion g := hc.symm ▸ x.property
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hval
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, Subtype.ext rfl⟩
  by_contra hn
  have h := Fintype.card_lt_of_surjective_not_injective f hs hn
  have hlt : S.card < totalRank g := by simpa [totalRank] using h
  rw [hr] at hlt
  exact (Nat.lt_irrefl _) hlt

private theorem assignment_disjoint {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    {g : Fin j → Blocks S} (hc : blockUnion g = S) (hr : totalRank g = S.card) :
    ∀ i l, i ≠ l → Disjoint (g i).val (g l).val := by
  intro i l hne
  apply Finset.disjoint_left.mpr
  intro x hi hl
  have h := incidence_injective hc hr (a₁ := ⟨i, ⟨x, hi⟩⟩) (a₂ := ⟨l, ⟨x, hl⟩⟩)
    (Subtype.ext rfl)
  exact hne (congrArg Sigma.fst h)

private theorem assignment_injective {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    {g : Fin j → Blocks S} (hc : blockUnion g = S) (hr : totalRank g = S.card) :
    Function.Injective (fun i => (g i).val) := by
  intro i l he
  by_contra hn
  obtain ⟨v, hv⟩ := blockNonempty (g i)
  change (g i).val = (g l).val at he
  exact Finset.disjoint_left.mp (assignment_disjoint hc hr i l hn) hv (he ▸ hv)

private theorem union_encodedPartition {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    (g : Fin j → Blocks S) : (encodedPartition g).biUnion id = blockUnion g := by
  ext x
  simp [encodedPartition, blockUnion]

private theorem isPartition_of_assignment {α : Type*} [DecidableEq α]
    {S : Finset α} {j : ℕ} {g : Fin j → Blocks S} (hg : g ∈ exactAssignments S j) :
    IsPartition S (encodedPartition g) := by
  classical
  obtain ⟨hc, hr⟩ := (Finset.mem_filter.mp hg).2
  refine ⟨?_, ?_, (union_encodedPartition g).trans hc⟩
  · intro B hB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨blockNonempty (g i), blockSubset (g i)⟩
  · intro B hB C hC hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hC
    exact assignment_disjoint hc hr i l (fun h => hne (congrArg (fun i => (g i).val) h))

private theorem weight_of_assignment {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    (w : Finset α → ℝ) {g : Fin j → Blocks S} (hg : g ∈ exactAssignments S j) :
    orderedWeight w g = partitionWeight w (encodedPartition g) := by
  classical
  obtain ⟨hc, hr⟩ := (Finset.mem_filter.mp hg).2
  exact (Finset.prod_image (assignment_injective hc hr).injOn).symm


private def assignmentFiber {α : Type*} [DecidableEq α] (S : Finset α) (j : ℕ)
    (P : Finset (Finset α)) : Finset (Fin j → Blocks S) :=
  (exactAssignments S j).filter fun g => encodedPartition g = P

private theorem fiber_image_card {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    {P : Finset (Finset α)} {g : Fin j → Blocks S} (hg : g ∈ assignmentFiber S j P) :
    P.card = j := by
  classical
  obtain ⟨ha, himg⟩ := Finset.mem_filter.mp hg
  obtain ⟨hc, hr⟩ := (Finset.mem_filter.mp ha).2
  rw [← himg]
  unfold encodedPartition
  rw [Finset.card_image_of_injective _ (assignment_injective hc hr)]
  exact Fintype.card_fin j

private noncomputable def assignmentToEquiv {α : Type*} [DecidableEq α] {S : Finset α}
    {j : ℕ} {P : Finset (Finset α)} (g : ↥(assignmentFiber S j P)) : Fin j ≃ ↥P := by
  classical
  have ha := (Finset.mem_filter.mp g.property).1
  have himg := (Finset.mem_filter.mp g.property).2
  have hc := (Finset.mem_filter.mp ha).2.1
  have hr := (Finset.mem_filter.mp ha).2.2
  let f (i : Fin j) : ↥P :=
    ⟨(g.val i).val, by
      have hm : (g.val i).val ∈ encodedPartition g.val :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (congrArg (fun Q : Finset (Finset α) => (g.val i).val ∈ Q) himg).mp hm⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · exact fun a b he => assignment_injective hc hr (congrArg (fun x : ↥P => x.val) he)
  · intro B
    have hB : B.val ∈ encodedPartition g.val := by
      simpa only [himg] using B.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hB
    exact ⟨i, Subtype.ext hi⟩

private noncomputable def equivToAssignment {α : Type*} [DecidableEq α] {S : Finset α}
    {j : ℕ} {P : Finset (Finset α)} (hP : IsPartition S P) (e : Fin j ≃ ↥P) :
    ↥(assignmentFiber S j P) := by
  classical
  let g (i : Fin j) : Blocks S := ⟨(e i).val, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hP.1 _ (e i).property).2, (hP.1 _ (e i).property).1⟩⟩
  have hPimg : encodedPartition g = P := by
    ext B
    constructor
    · intro hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      exact (e i).property
    · intro hB
      obtain ⟨i, hi⟩ := e.surjective ⟨B, hB⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩
  have hcover : blockUnion g = S :=
    (union_encodedPartition g).symm.trans (hPimg ▸ hP.2.2)
  have hd : ((Finset.univ : Finset (Fin j)) : Set (Fin j)).PairwiseDisjoint (fun i => (g i).val) := by
    intro a _ b _ hne
    apply hP.2.1 _ (e a).property _ (e b).property
    exact fun h => hne (e.injective (Subtype.ext h))
  have hdegree : totalRank g = S.card :=
    (Finset.card_biUnion hd).symm.trans (congrArg Finset.card hcover)
  exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcover, hdegree⟩,
    hPimg⟩⟩

private noncomputable def assignmentFiberEquiv {α : Type*} [DecidableEq α] {S : Finset α}
    {j : ℕ} {P : Finset (Finset α)} (hP : IsPartition S P) :
    ↥(assignmentFiber S j P) ≃ (Fin j ≃ ↥P) where
  toFun := assignmentToEquiv
  invFun := equivToAssignment hP
  left_inv := by intro g; apply Subtype.ext; funext i; exact Subtype.ext rfl
  right_inv := by intro e; ext i; rfl

private theorem assignmentFiber_card {α : Type*} [DecidableEq α] {S : Finset α} {j : ℕ}
    {P : Finset (Finset α)} (hP : IsPartition S P) :
    (assignmentFiber S j P).card = if P.card = j then j.factorial else 0 := by
  classical
  by_cases hc : P.card = j
  · rw [ite_eq_left hc, ← Fintype.card_coe]
    rw [Fintype.card_congr (assignmentFiberEquiv hP)]
    have e : Fin j ≃ ↥P := Fintype.equivOfCardEq (by simpa using hc.symm)
    rw [Fintype.card_equiv e, Fintype.card_fin]
  · rw [ite_eq_right hc]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro g hg
    exact hc (fiber_image_card hg)


private theorem sum_orderings {α : Type*} [DecidableEq α] (w : Finset α → ℝ)
    (S : Finset α) (j : ℕ) :
    (∑ g ∈ exactAssignments S j, orderedWeight w g) / (j.factorial : ℝ) =
      ∑ P ∈ partitions S, if P.card = j then partitionWeight w P else 0 := by
  classical
  have hmap : ∀ g ∈ exactAssignments S j, encodedPartition g ∈ partitions S :=
    fun _ hg => mem_partitions.mpr (isPartition_of_assignment hg)
  rw [← Finset.sum_fiberwise_of_maps_to hmap (orderedWeight w), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro P hP
  change (∑ g ∈ assignmentFiber S j P, orderedWeight w g) / (j.factorial : ℝ) = _
  have heq : ∑ g ∈ assignmentFiber S j P, orderedWeight w g =
      ∑ _g ∈ assignmentFiber S j P, partitionWeight w P := by
    apply Finset.sum_congr rfl
    intro g hg
    obtain ⟨ha, hi⟩ := Finset.mem_filter.mp hg
    exact (weight_of_assignment w ha).trans (congrArg (partitionWeight w) hi)
  rw [heq, Finset.sum_const, assignmentFiber_card (mem_partitions.mp hP)]
  by_cases hj : P.card = j
  · simp only [hj, ite_eq_left, nsmul_eq_mul]
    have hp : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp [hj]

theorem rank_transform {α : Type*} [DecidableEq α]
    (w : Finset α → ℝ) (S : Finset α) :
    transformNormalizer w S = normalizer w S := by
  classical
  unfold transformNormalizer exponentialCoeff normalizer
  simp_rw [Finset.mul_sum, ← mul_div_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_div, coefficient_cancellation, sum_orderings]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  have hp := mem_partitions.mp hP
  have hd : (P : Set (Finset α)).PairwiseDisjoint id := hp.2.1
  have hle := Finset.card_le_card_biUnion hd (fun B hB => (hp.1 B hB).1)
  rw [hp.2.2] at hle
  simp [Finset.sum_ite_eq, Nat.lt_succ_of_le hle]

end LinkedFeatures
