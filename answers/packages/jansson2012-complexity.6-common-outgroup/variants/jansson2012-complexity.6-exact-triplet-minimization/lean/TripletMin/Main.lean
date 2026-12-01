import TripletMin.Defs
import PartitionIE.Core

/-! New finite claims for the minimum-induced-triplet application.
The standard Aho-component recurrence is cited mathematical background.
This source-reviewed draft has not been compiled or kernel checked.
-/

open scoped BigOperators

namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable

theorem component_count_le {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α)
    (h : ComponentPartition S blocks) : c ≤ S.card := by
  classical
  obtain ⟨hnon, _hsub, hdisj, hcover⟩ := h
  have hd : ((Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint blocks := by
    intro i _ j _ hij
    exact hdisj hij
  have hcard : S.card = ∑ i : Fin c, (blocks i).card := by
    rw [← hcover]
    exact Finset.card_biUnion hd
  rw [hcard]
  calc
    c = ∑ _i : Fin c, 1 := by simp
    _ ≤ ∑ i : Fin c, (blocks i).card :=
      Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hnon i)

theorem totalCost_eq_joinScore {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (p : PartitionIE.Plan c r) :
    PartitionIE.totalCost (localWeights S blocks opt) p = joinScore S blocks opt p := by
  simp [PartitionIE.totalCost, localWeights, childCost, joinScore,
    Finset.sum_add_distrib]

theorem empty_child_cost {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hzero : opt ∅ = 0) : childCost S blocks opt ∅ = 0 := by
  simp [childCost, PartitionIE.mergeBlocks, hzero]

theorem local_coefficient_iff {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap q : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) (hq : q ≤ cap) :
    0 < (localPolynomial (r := r) cap S blocks opt).coeff ((cap + 1) * c + q) ↔
      ∃ p : PartitionIE.Plan c r,
        PartitionIE.Allowed (localFamilies S blocks) p ∧
          PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q := by
  simpa only [localPolynomial, PartitionIE.Good, totalCost_eq_joinScore] using
    (PartitionIE.coefficient_pos_iff cap q (localFamilies (r := r) S blocks)
      (localWeights S blocks opt) hq)

theorem stepCosts_eq_algebraicCosts {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) :
    stepCosts (r := r) cap S blocks opt =
      PartitionIE.algebraicCosts cap (localFamilies (r := r) S blocks)
        (localWeights S blocks opt) := by
  classical
  ext q
  simp only [stepCosts, PartitionIE.algebraicCosts, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (local_coefficient_iff (r := r) cap q S blocks opt (by omega)).mpr hp⟩
  · rintro ⟨hq, hp⟩
    exact ⟨hq, (local_coefficient_iff (r := r) cap q S blocks opt (by omega)).mp hp⟩

theorem subset_weight_sum {α : Type*} [DecidableEq α] (U : Finset α) :
    (∑ S ∈ U.powerset, (2 : ℝ) ^ S.card) = (3 : ℝ) ^ U.card := by
  simpa only [one_pow,mul_one,show (2 : ℝ)+1=3 by norm_num] using (Finset.sum_pow_mul_eq_add_pow (2 : ℝ) 1 U)

theorem finite_work_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ)
    (hc : ∀ S ∈ U.powerset, c S ≤ S.card) :
    PartitionIE.componentWork U c ≤ (3 : ℝ) ^ U.card := by
  calc
    PartitionIE.componentWork U c ≤ ∑ S ∈ U.powerset, (2 : ℝ) ^ S.card := by
      apply Finset.sum_le_sum
      intro S hS
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hc S hS)
    _ = (3 : ℝ) ^ U.card := subset_weight_sum U

theorem charged_work_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ) (charge : Finset α → ℝ)
    (factor : ℝ) (hf : 0 ≤ factor)
    (hc : ∀ S ∈ U.powerset, c S ≤ S.card)
    (hcharge : ∀ S ∈ U.powerset, charge S ≤ factor * (2 : ℝ) ^ c S) :
    (∑ S ∈ U.powerset, charge S) ≤ factor * (3 : ℝ) ^ U.card := by
  calc
    (∑ S ∈ U.powerset, charge S) ≤ ∑ S ∈ U.powerset, factor * (2 : ℝ) ^ c S :=
      Finset.sum_le_sum hcharge
    _ = factor * PartitionIE.componentWork U c := by
      simp only [PartitionIE.componentWork, Finset.mul_sum]
    _ ≤ factor * (3 : ℝ) ^ U.card := mul_le_mul_of_nonneg_left
      (finite_work_bound U c hc) hf

/-- Multiplicity one is the literal unique-slot condition. -/
theorem exactPartition_iff_unique_slot {c r : ℕ} (p : PartitionIE.Plan c r) :
    PartitionIE.ExactPartition p ↔ ∀ x : Fin c, ∃! i : Fin r, x ∈ p i := by
  classical
  constructor
  · intro hp x
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hp x)
    refine ⟨i, ?_, ?_⟩
    · have hm : i ∈ Finset.univ.filter (fun j => x ∈ p j) := by
        rw [hi]
        exact Finset.mem_singleton_self i
      exact (Finset.mem_filter.mp hm).2
    · intro j hj
      have hm : j ∈ Finset.univ.filter (fun k => x ∈ p k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hi] at hm
      exact Finset.mem_singleton.mp hm
  · intro hp x
    obtain ⟨i, hi, hu⟩ := hp x
    apply Finset.card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact hu j
    · rintro rfl
      exact hi

theorem mem_planBlocks {c r : ℕ} (p : PartitionIE.Plan c r)
    (B : Finset (Fin c)) :
    B ∈ planBlocks p ↔ ∃ i, (p i).Nonempty ∧ p i = B := by
  classical
  simp [planBlocks]

/-- Unpadding an exact plan yields a genuine unordered disjoint cover. -/
theorem planBlocks_partition {c r : ℕ} (p : PartitionIE.Plan c r)
    (hp : PartitionIE.ExactPartition p) : UnorderedPartition (planBlocks p) := by
  classical
  have hu := (exactPartition_iff_unique_slot p).mp hp
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, hi, rfl⟩ := (mem_planBlocks p B).mp hB
    exact hi
  · intro B hB C hC hBC
    obtain ⟨i, _hi, rfl⟩ := (mem_planBlocks p B).mp hB
    obtain ⟨j, _hj, rfl⟩ := (mem_planBlocks p C).mp hC
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, _hk, huniq⟩ := hu x
    have hij : i = j := (huniq i hxi).trans (huniq j hxj).symm
    exact hBC (congrArg p hij)
  · apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro x _
    obtain ⟨i, hi, _⟩ := hu x
    exact Finset.mem_biUnion.mpr
      ⟨p i, (mem_planBlocks p (p i)).mpr ⟨i, ⟨x, hi⟩, rfl⟩, hi⟩

/-- Choose a representative component from each block as its slot; all other
slots are empty. Disjointness makes these representatives injective. -/
theorem unordered_partition_padding {c : ℕ} (Q : Finset (Finset (Fin c)))
    (hQ : UnorderedPartition Q) :
    ∃ p : PartitionIE.Plan c c,
      PartitionIE.ExactPartition p ∧ planBlocks p = Q := by
  classical
  obtain ⟨hnon, hdisj, hcover⟩ := hQ
  let rep : Q → Fin c := fun B => (hnon B.1 B.2).choose
  have hrep (B : Q) : rep B ∈ B.1 := (hnon B.1 B.2).choose_spec
  have hinj : Function.Injective rep := by
    intro B C heq
    apply Subtype.ext
    by_contra hBC
    apply (Finset.disjoint_left.mp (hdisj B.2 C.2 hBC)) (hrep B)
    simpa only [heq,id_eq] using hrep C
  let p : PartitionIE.Plan c c := fun i =>
    if h : ∃ B : Q, rep B = i then (Classical.choose h).1 else ∅
  have hplaced (B : Q) : p (rep B) = B.1 := by
    have hex : ∃ C : Q, rep C = rep B := ⟨B, rfl⟩
    dsimp only [p]
    rw [dif_pos hex]
    exact congrArg Subtype.val (hinj (Classical.choose_spec hex))
  have hcases (i : Fin c) :
      p i = ∅ ∨ ∃ B : Q, p i = B.1 ∧ rep B = i := by
    by_cases hex : ∃ B : Q, rep B = i
    · right
      refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
      dsimp only [p]
      rw [dif_pos hex]
    · left
      dsimp only [p]
      exact dif_neg hex
  have hmembership (i x : Fin c) (hx : x ∈ p i) :
      ∃ B : Q, x ∈ B.1 ∧ rep B = i := by
    rcases hcases i with hempty | ⟨B, hB, hr⟩
    · simp [hempty] at hx
    · exact ⟨B, hB ▸ hx, hr⟩
  refine ⟨p, ?_, ?_⟩
  · apply (exactPartition_iff_unique_slot p).mpr
    intro x
    have hx : x ∈ Q.biUnion id := by
      rw [hcover]
      exact Finset.mem_univ x
    obtain ⟨B, hBQ, hxB⟩ := Finset.mem_biUnion.mp hx
    let b : Q := ⟨B, hBQ⟩
    refine ⟨rep b, ?_, ?_⟩
    · change x∈p (rep b)
      rw [hplaced b]
      exact hxB
    · intro i hxi
      obtain ⟨d, hxd, hdi⟩ := hmembership i x hxi
      have hdb : d = b := by
        apply Subtype.ext
        by_contra hne
        exact (Finset.disjoint_left.mp (hdisj d.2 b.2 hne)) hxd hxB
      rw [hdb] at hdi
      exact hdi.symm
  · ext B
    rw [mem_planBlocks]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hcases i with hempty | ⟨b, hb, _⟩
      · exact False.elim (hi.ne_empty hempty)
      · rw [hb]
        exact b.2
    · intro hBQ
      let b : Q := ⟨B, hBQ⟩
      refine ⟨rep b, ?_, hplaced b⟩
      rw [hplaced b]
      exact hnon B hBQ

theorem partition_block_proper {c : ℕ} (Q : Finset (Finset (Fin c)))
    (hQ : UnorderedPartition Q) (htwo : 2 ≤ Q.card)
    (B : Finset (Fin c)) (hB : B ∈ Q) : B ⊂ Finset.univ := by
  classical
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_univ B, ?_⟩
  intro heq
  obtain ⟨C, hC, hCB⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) B
  obtain ⟨x, hxC⟩ := hQ.1 C hC
  have hxB : x ∈ B := by rw [heq]; exact Finset.mem_univ x
  exact (Finset.disjoint_left.mp (hQ.2.1 hC hB hCB)) hxC hxB

theorem mergeBlocks_proper {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α)
    (hblocks : ComponentPartition S blocks) (B : Finset (Fin c))
    (hB : B ⊂ Finset.univ) : PartitionIE.mergeBlocks blocks B ⊂ S := by
  classical
  have hsub : PartitionIE.mergeBlocks blocks B ⊆ S := by
    intro x hx
    obtain ⟨i, _hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hblocks.2.1 i hxi
  obtain ⟨i, _hi, hiB⟩ := Finset.exists_of_ssubset hB
  obtain ⟨x, hxi⟩ := hblocks.1 i
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  refine ⟨x, hblocks.2.1 i hxi, ?_⟩
  intro hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
  have hij : i ≠ j := by
    intro heq
    apply hiB
    simpa only [heq] using hj
  exact (Finset.disjoint_left.mp (hblocks.2.2.1 hij)) hxi hxj

/-- With a nonempty component universe, proper child merges force at least two
nonempty blocks. This excludes the forbidden one-child root. -/
theorem proper_partition_card_ge_two {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α)
    (hcover : PartitionIE.mergeBlocks blocks Finset.univ = S) (hc : 0 < c)
    (Q : Finset (Finset (Fin c))) (hQ : UnorderedPartition Q)
    (hproper : ∀ B ∈ Q, PartitionIE.mergeBlocks blocks B ⊂ S) :
    2 ≤ Q.card := by
  classical
  by_contra hn
  have hsmall : Q.card ≤ 1 := by omega
  let x : Fin c := ⟨0, hc⟩
  have hx : x ∈ Q.biUnion id := by rw [hQ.2.2]; exact Finset.mem_univ x
  obtain ⟨B, hB, _hxB⟩ := Finset.mem_biUnion.mp hx
  have hsingle : Q = {B} := by
    ext C
    simp only [Finset.mem_singleton]
    constructor
    · intro hC
      exact Finset.card_le_one.mp hsmall C hC B hB
    · rintro rfl
      exact hB
  have hBuniv : B = Finset.univ := by
    have hu := hQ.2.2
    simpa only [hsingle, Finset.singleton_biUnion, id_eq] using hu
  have hbad := hproper B hB
  rw [hBuniv, hcover] at hbad
  exact (lt_irrefl S) hbad

theorem allowed_local_iff_blocks_proper {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (p : PartitionIE.Plan c r) :
    PartitionIE.Allowed (localFamilies S blocks) p ↔
      ∀ B ∈ planBlocks p, PartitionIE.mergeBlocks blocks B ⊂ S := by
  classical
  constructor
  · intro ha B hB
    obtain ⟨i, hi, heq⟩ := (mem_planBlocks p B).mp hB
    have hallowed := ha i
    change p i ∈ PartitionIE.permittedBlocks S blocks at hallowed
    rcases (Finset.mem_filter.mp hallowed).2 with hempty | hproper
    · exact False.elim (hi.ne_empty hempty)
    · simpa only [heq] using hproper
  · intro h i
    change p i ∈ PartitionIE.permittedBlocks S blocks
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hempty : p i = ∅
    · exact Or.inl hempty
    · exact Or.inr (h (p i) ((mem_planBlocks p (p i)).mpr
        ⟨i, Finset.nonempty_iff_ne_empty.mpr hempty, rfl⟩))

/-- Zero-cost empty padding and uniqueness of nonempty slots preserve the sum. -/
theorem joinScore_eq_sum_planBlocks {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hzero : opt ∅ = 0) (p : PartitionIE.Plan c r)
    (hp : PartitionIE.ExactPartition p) :
    joinScore S blocks opt p = ∑ B ∈ planBlocks p, childCost S blocks opt B := by
  classical
  let active := Finset.univ.filter fun i : Fin r => (p i).Nonempty
  have hinj : Set.InjOn p (active : Set (Fin r)) := by
    intro i hi j _hj hij
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨k, _hk, hu⟩ := (exactPartition_iff_unique_slot p).mp hp x
    exact (hu i hx).trans (hu j (show x∈p j from by rw [← hij]; exact hx)).symm
  have hsum : (∑ i : Fin r, childCost S blocks opt (p i)) =
      ∑ i ∈ active, childCost S blocks opt (p i) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _hi hnot
    have hempty : p i = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hnon
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnon⟩)
    rw [hempty, empty_child_cost S blocks opt hzero]
  rw [← totalCost_eq_joinScore]
  change (∑ i : Fin r, childCost S blocks opt (p i)) =
    ∑ B ∈ active.image p, childCost S blocks opt B
  rw [Finset.sum_image hinj]
  exact hsum

/-- The full finite bridge used in the MinIS specialization: padding and
unpadding preserve exactly the recurrence's unordered root partitions and cost. -/
theorem local_plan_iff_unordered_partition {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hblocks : ComponentPartition S blocks) (hc : 0 < c) (hzero : opt ∅ = 0)
    (q : ℕ) :
    (∃ p : PartitionIE.Plan c c,
      PartitionIE.Allowed (localFamilies S blocks) p ∧
        PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q) ↔
      ∃ Q : Finset (Finset (Fin c)), UnorderedPartition Q ∧ 2 ≤ Q.card ∧
        (∑ B ∈ Q, childCost S blocks opt B) = q := by
  classical
  constructor
  · rintro ⟨p, ha, hp, hq⟩
    have hQ := planBlocks_partition p hp
    have hproper := (allowed_local_iff_blocks_proper S blocks p).mp ha
    refine ⟨planBlocks p, hQ,
      proper_partition_card_ge_two S blocks hblocks.2.2.2 hc _ hQ hproper, ?_⟩
    rw [← joinScore_eq_sum_planBlocks S blocks opt hzero p hp]
    exact hq
  · rintro ⟨Q, hQ, htwo, hq⟩
    obtain ⟨p, hp, hpQ⟩ := unordered_partition_padding Q hQ
    refine ⟨p, ?_, hp, ?_⟩
    · apply (allowed_local_iff_blocks_proper S blocks p).mpr
      intro B hB
      rw [hpQ] at hB
      exact mergeBlocks_proper S blocks hblocks B
        (partition_block_proper Q hQ htwo B hB)
    · rw [joinScore_eq_sum_planBlocks S blocks opt hzero p hp, hpQ]
      exact hq

/-- The coefficient test refers directly to the unordered root partitions of
the adopted recurrence, with no assumed padding correspondence. -/
theorem local_coefficient_iff_unordered_partition {α : Type*} [DecidableEq α]
    {c : ℕ} (cap q : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) (hblocks : ComponentPartition S blocks)
    (hc : 0 < c) (hzero : opt ∅ = 0) (hq : q ≤ cap) :
    0 < (localPolynomial (r := c) cap S blocks opt).coeff ((cap + 1) * c + q) ↔
      ∃ Q : Finset (Finset (Fin c)), UnorderedPartition Q ∧ 2 ≤ Q.card ∧
        (∑ B ∈ Q, childCost S blocks opt B) = q := by
  exact (local_coefficient_iff (r := c) cap q S blocks opt hq).trans
    (local_plan_iff_unordered_partition S blocks opt hblocks hc hzero q)

theorem additional_order_iff (required a b : ℕ)
    (ha : required ≤ a) (hb : required ≤ b) :
    a - required ≤ b - required ↔ a ≤ b := by
  omega

theorem additional_equality_iff (required a b : ℕ)
    (ha : required ≤ a) (hb : required ≤ b) :
    a - required = b - required ↔ a = b := by
  omega

end
end TripletMin
