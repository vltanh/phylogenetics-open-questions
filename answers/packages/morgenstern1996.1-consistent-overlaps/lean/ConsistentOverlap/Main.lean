module

public import ConsistentOverlap.Defs

open ConsistentOverlap
@[expose] public section

open scoped BigOperators

namespace ConsistentOverlapChallenge

private def witnessPoints (e : Witness) : Finset (ℤ × ℤ) :=
  (Finset.Icc e.first e.last).image (fun p => (p, p + e.displacement))

private theorem witness_mem_points (e : Witness) (p q : ℤ) :
    (p, q) ∈ witnessPoints e ↔ e.maps p q := by
  simp only [witnessPoints, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, Witness.maps]
  constructor
  · rintro ⟨a, ⟨hl, hu⟩, rfl, he⟩
    exact ⟨hl, hu, he.symm⟩
  · rintro ⟨hl, hu, he⟩
    exact ⟨p, ⟨hl, hu⟩, rfl, he.symm⟩

set_option maxHeartbeats 1200000 in
theorem per_row_feasibility {ι : Type*} (W : ι → Witness) (H : Finset ι) :
    columnEmbedding W H ↔ ∀ row, ordered (unionMap W H row) := by
  classical
  constructor
  · rintro ⟨ref, rows, href, hrows, hrel⟩ row p q p' q' ⟨i, hi, hir, hm⟩ ⟨j, hj, hjr, hn⟩
    have h1 : ref p = rows row q := by simpa [hir] using hrel i hi p q hm
    have h2 : ref p' = rows row q' := by simpa [hjr] using hrel j hj p' q' hn
    constructor
    · intro he
      apply (hrows row).injective
      rw [← h1, ← h2, he]
    · intro hp
      rw [← (hrows row).lt_iff_lt, ← h1, ← h2]
      exact href hp
  · intro ho
    let allPoints := H.biUnion (fun i => witnessPoints (W i))
    let rowPoints (w : ℕ) := H.biUnion (fun i => if (W i).row = w then witnessPoints (W i) else ∅)
    have hPoints (w : ℕ) (p q : ℤ) : (p, q) ∈ rowPoints w ↔ unionMap W H w p q := by
      constructor
      · intro hm
        obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.mp hm
        by_cases hr : (W i).row = w
        · exact ⟨i, hi, hr, (witness_mem_points (W i) p q).mp (by simpa [hr] using hm)⟩
        · simp [hr] at hm
      · rintro ⟨i, hi, hr, hm⟩
        exact Finset.mem_biUnion.mpr ⟨i, hi, by
          simpa [hr] using (witness_mem_points (W i) p q).mpr hm⟩
    have hSub (w : ℕ) : rowPoints w ⊆ allPoints := by
      rintro ⟨p, q⟩ hm
      obtain ⟨i, hi, _, hp⟩ := (hPoints w p q).mp hm
      exact Finset.mem_biUnion.mpr ⟨i, hi, (witness_mem_points (W i) p q).mpr hp⟩
    let B : ℤ := ∑ z ∈ allPoints, |z.2|
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hBound (z : ℤ × ℤ) (hz : z ∈ allPoints) : |z.2| ≤ B :=
      Finset.single_le_sum (fun z _ => abs_nonneg z.2) hz
    let C := 2 * B + 1
    have hC : 0 < C := by dsimp [C]; omega
    let offset : ℤ × ℤ → ℤ := fun z => C * z.1 - z.2
    let floor := (insert 0 (allPoints.image offset)).min' (by simp)
    have hFloor (z : ℤ × ℤ) (hz : z ∈ allPoints) : floor ≤ offset z :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem offset hz))
    let values (w : ℕ) (q : ℤ) :=
      insert floor (((rowPoints w).filter (fun z => z.2 ≤ q)).image offset)
    let largest (w : ℕ) (q : ℤ) : ℤ := (values w q).max' (by simp [values])
    have hMono (w : ℕ) : Monotone (largest w) := by
      intro a b hab
      apply Finset.max'_le
      intro x hx
      apply Finset.le_max'
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self _ _
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hm, hza⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨hm, hza.trans hab⟩))
    refine ⟨fun p => C * p, fun w q => q + largest w q,
      fun a b hab => mul_lt_mul_of_pos_left hab hC, ?_, ?_⟩
    · intro w a b hab
      have h := hMono w hab.le
      change a + largest w a < b + largest w b
      omega
    · intro i hi p q hmap
      let w := (W i).row
      have hp : (p, q) ∈ rowPoints w := (hPoints w p q).mpr ⟨i, hi, rfl, hmap⟩
      have hFiltered : (p, q) ∈ (rowPoints w).filter (fun z => z.2 ≤ q) :=
        Finset.mem_filter.mpr ⟨hp, le_rfl⟩
      have hMember : offset (p, q) ∈ values w q :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem offset hFiltered)
      have hLow : offset (p, q) ≤ largest w q :=
        Finset.le_max' (values w q) _ hMember
      have hHigh : largest w q ≤ offset (p, q) := by
        apply Finset.max'_le
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hFloor _ (hSub w hp)
        · obtain ⟨⟨p', q'⟩, hz, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hrow, hq⟩ := Finset.mem_filter.mp hz
          have hr := (hPoints w p' q').mp hrow
          have hmain := (hPoints w p q).mp hp
          have hle : p' ≤ p := by
            by_contra hn
            exact (not_lt_of_ge hq) ((ho w p q p' q' hmain hr).2 (by omega))
          rcases lt_or_eq_of_le hle with hlt | he
          · have hq' := (abs_le.mp (hBound (p', q') (hSub w hrow))).1
            have hq'' := (abs_le.mp (hBound (p, q) (hSub w hp))).2
            have hm := mul_nonneg hC.le (show 0 ≤ p - p' - 1 by omega)
            dsimp [offset, C] at *
            nlinarith
          · have hqe := (ho w p' q' p q hr hmain).1 he
            simp [offset, he, hqe]
      change C * p = q + largest w q
      rw [le_antisymm hHigh hLow]
      simp [offset]

private theorem row_filter_map_iff {ι : Type*} (W : ι → Witness) (H : Finset ι)
    (w : ℕ) (p q : ℤ) [DecidablePred (fun i => (W i).row = w)] :
    unionMap W (H.filter (fun i => (W i).row = w)) w p q ↔ unionMap W H w p q := by
  constructor
  · rintro ⟨i, hi, hr, hm⟩
    exact ⟨i, (Finset.mem_filter.mp hi).1, hr, hm⟩
  · rintro ⟨i, hi, hr, hm⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hr⟩, hr, hm⟩

private theorem embedding_mono {ι : Type*} (W : ι → Witness) {A B : Finset ι}
    (h : A ⊆ B) (hb : columnEmbedding W B) : columnEmbedding W A := by
  obtain ⟨ref, rows, hr, hw, he⟩ := hb
  exact ⟨ref, rows, hr, hw, fun i hi => he i (h hi)⟩

private theorem ordered_mono {R S : ℤ → ℤ → Prop}
    (h : ∀ p q, R p q → S p q) (hs : ordered S) : ordered R :=
  fun p q p' q' ha hb => hs p q p' q' (h p q ha) (h p' q' hb)

private theorem row_union_monotone {ι : Type*} (W : ι → Witness) {A B : Finset ι}
    (h : A ⊆ B) (w : ℕ) {p q : ℤ} : unionMap W A w p q → unionMap W B w p q := by
  rintro ⟨i, hi, hr, hp⟩
  exact ⟨i, h hi, hr, hp⟩

theorem separate_row_optima {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (library H : Finset ι) (included : H ⊆ library)
    (choices : ∀ w, bestForRow W library (H.filter (fun i => (W i).row = w)) w) :
    columnEmbedding W H ∧
      ∀ E ⊆ library, columnEmbedding W E → reward W E ≤ reward W H := by
  constructor
  · apply (per_row_feasibility W H).2
    intro w
    exact ordered_mono (fun p q => (row_filter_map_iff W H w p q).2) (choices w).2.2.1
  · intro E he hf
    let rows := library.image (fun i => (W i).row)
    have hE (i : ι) (hi : i ∈ E) : (W i).row ∈ rows := Finset.mem_image_of_mem _ (he hi)
    have hH (i : ι) (hi : i ∈ H) : (W i).row ∈ rows := Finset.mem_image_of_mem _ (included hi)
    unfold reward
    rw [← Finset.sum_fiberwise_of_maps_to hE, ← Finset.sum_fiberwise_of_maps_to hH]
    apply Finset.sum_le_sum
    intro w _
    exact (choices w).2.2.2 _ (fun i hi => he (Finset.mem_filter.mp hi).1)
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (ordered_mono (fun p q => (row_filter_map_iff W E w p q).1)
        ((per_row_feasibility W E).1 hf w))

private noncomputable def selectedInChain {ι : Type*} (W : ι → Witness) (library : Finset ι)
    (row : ℕ) (chain : List Block) : Finset ι := by
  classical
  exact chain.foldr (fun b chosen => blockWitnesses W library row b ∪ chosen) ∅

private theorem mem_selected_chain {ι : Type*} (W : ι → Witness) (library : Finset ι)
    (row : ℕ) (chain : List Block) (i : ι) :
    i ∈ selectedInChain W library row chain ↔ ∃ b ∈ chain, i ∈ blockWitnesses W library row b := by
  classical
  induction chain with
  | nil => simp [selectedInChain]
  | cons a rest ih =>
    change i ∈ blockWitnesses W library row a ∪ selectedInChain W library row rest ↔ _
    rw [Finset.mem_union, ih]
    constructor
    · rintro (h | ⟨b, hb, hi⟩)
      · exact ⟨a, List.mem_cons_self, h⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, hi⟩
    · rintro ⟨b, hb, hi⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl hi
      · exact Or.inr ⟨b, hb, hi⟩

private theorem block_mem_data {ι : Type*} (W : ι → Witness) (library : Finset ι)
    (row : ℕ) (b : Block) (i : ι) (h : i ∈ blockWitnesses W library row b) :
    i ∈ library ∧ contains row b (W i) := by
  classical
  exact Finset.mem_filter.mp h

private theorem chain_comparable (chain : List Block) (h : chain.Pairwise Block.before)
    (a b : Block) (ha : a ∈ chain) (hb : b ∈ chain) :
    a = b ∨ a.before b ∨ b.before a := by
  induction chain with
  | nil => simp at ha
  | cons first rest ih =>
    obtain ⟨hf, hr⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with hfa | hat
    · subst a
      rcases List.mem_cons.mp hb with hfb | hbt
      · exact Or.inl hfb.symm
      · exact Or.inr (Or.inl (hf b hbt))
    · rcases List.mem_cons.mp hb with hfb | hbt
      · subst b
        exact Or.inr (Or.inr (hf a hat))
      · exact ih hr hat hbt

private theorem ordered_block_points {ι : Type*} (W : ι → Witness) (row : ℕ)
    (a b : Block) (i j : ι) (hi : contains row a (W i)) (hj : contains row b (W j))
    (hab : a.before b) {p q p' q' : ℤ}
    (hip : (W i).maps p q) (hjp : (W j).maps p' q') : p < p' ∧ q < q' := by
  obtain ⟨_, hid, hil, hiu⟩ := hi
  obtain ⟨_, hjd, hjl, hju⟩ := hj
  obtain ⟨hi1, hi2, hi3⟩ := hip
  obtain ⟨hj1, hj2, hj3⟩ := hjp
  obtain ⟨hRef, hTarget⟩ := hab
  omega

theorem blocks_realize_weights {ι : Type*} (W : ι → Witness) (library : Finset ι)
    (valid : ∀ i ∈ library, (W i).valid) (row : ℕ) (chain : List Block)
    (orderedBlocks : chain.Pairwise Block.before)
    (members : ∀ B ∈ chain, candidate W library row B) :
    ∃ H ⊆ library, (∀ i ∈ H, (W i).row = row) ∧ columnEmbedding W H ∧
      reward W H = chainScore W library row chain := by
  classical
  let H := selectedInChain W library row chain
  have hin (i : ι) (hi : i ∈ H) :
      ∃ b ∈ chain, i ∈ library ∧ contains row b (W i) := by
    obtain ⟨b, hb, hm⟩ := (mem_selected_chain W library row chain i).mp hi
    exact ⟨b, hb, block_mem_data W library row b i hm⟩
  refine ⟨H, fun i hi => by obtain ⟨_, _, h, _⟩ := hin i hi; exact h,
    fun i hi => by obtain ⟨_, _, _, h⟩ := hin i hi; exact h.1, ?_, ?_⟩
  · apply (per_row_feasibility W H).mpr
    rintro w p q p' q' ⟨i, hi, _, hpi⟩ ⟨j, hj, _, hpj⟩
    obtain ⟨a, ha, _, hia⟩ := hin i hi
    obtain ⟨b, hb, _, hjb⟩ := hin j hj
    rcases chain_comparable chain orderedBlocks a b ha hb with rfl | hf | hr
    · have hdi := hia.2.1
      have hdj := hjb.2.1
      have hq := hpi.2.2
      have hq' := hpj.2.2
      omega
    · obtain ⟨h, h'⟩ := ordered_block_points W row a b i j hia hjb hf hpi hpj
      omega
    · obtain ⟨h, h'⟩ := ordered_block_points W row b a j i hjb hia hr hpj hpi
      omega
  · change reward W (selectedInChain W library row chain) = chainScore W library row chain
    clear hin H members
    induction chain with
    | nil => simp [selectedInChain, chainScore, reward]
    | cons head tail ih =>
      obtain ⟨hBefore, hTail⟩ := List.pairwise_cons.mp orderedBlocks
      have hd : Disjoint (blockWitnesses W library row head) (selectedInChain W library row tail) := by
        refine Finset.disjoint_left.mpr ?_
        intro i hi ht
        obtain ⟨b, hb, hj⟩ := (mem_selected_chain W library row tail i).mp ht
        obtain ⟨hli, hci⟩ := block_mem_data W library row head i hi
        obtain ⟨_, hcj⟩ := block_mem_data W library row b i hj
        have h := (hBefore b hb).1
        have hh := hci.2.2.2
        have hjl := hcj.2.2.1
        have hv := (valid i hli).1
        omega
      change reward W (blockWitnesses W library row head ∪ selectedInChain W library row tail) =
        reward W (blockWitnesses W library row head) + chainScore W library row tail
      have he := ih hTail
      unfold reward at he ⊢
      rw [Finset.sum_union hd, he]

theorem overlapping_witness_displacements {ι : Type*} (W : ι → Witness) (H : Finset ι)
    (feasible : columnEmbedding W H) (i j : ι) (hi : i ∈ H) (hj : j ∈ H)
    (sameRow : (W i).row = (W j).row) (p : ℤ)
    (hiBounds : (W i).first ≤ p ∧ p ≤ (W i).last)
    (hjBounds : (W j).first ≤ p ∧ p ≤ (W j).last) :
    (W i).displacement = (W j).displacement := by
  have h := (per_row_feasibility W H).mp feasible (W i).row
  have h1 : unionMap W H (W i).row p (p + (W i).displacement) :=
    ⟨i, hi, rfl, hiBounds.1, hiBounds.2, rfl⟩
  have h2 : unionMap W H (W i).row p (p + (W j).displacement) :=
    ⟨j, hj, sameRow.symm, hjBounds.1, hjBounds.2, rfl⟩
  exact add_left_cancel ((h _ _ _ _ h1 h2).1 rfl)

theorem bipartite_conflict_cover {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (left right kept : Finset ι) (row : ℕ) (disjoint : Disjoint left right)
    (oneRow : ∀ i ∈ left ∪ right, (W i).row = row)
    (leftOK : columnEmbedding W left) (rightOK : columnEmbedding W right)
    (included : kept ⊆ left ∪ right) :
    columnEmbedding W kept ↔ cover W left right ((left ∪ right) \ kept) := by
  constructor
  · intro hk i hi j hj hc
    by_contra hn
    have hin : i ∈ kept := by
      by_contra h
      exact hn (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hi, h⟩))
    have hjn : j ∈ kept := by
      by_contra h
      exact hn (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hj, h⟩))
    apply hc
    refine ordered_mono ?_ ((per_row_feasibility W kept).mp hk row)
    intro p q h
    rcases h with hp | hq
    · exact ⟨i, hin, oneRow i (included hin), hp⟩
    · exact ⟨j, hjn, oneRow j (included hjn), hq⟩
  · intro hc
    apply (per_row_feasibility W kept).mpr
    rintro w p q p' q' ⟨i, hi, hir, hp⟩ ⟨j, hj, hjr, hq⟩
    have hSame (A : Finset ι) (ha : columnEmbedding W A) (hia : i ∈ A) (hja : j ∈ A) :=
      (per_row_feasibility W A).mp ha w p q p' q' ⟨i, hia, hir, hp⟩ ⟨j, hja, hjr, hq⟩
    have hAcross (a b : ι) (aL : a ∈ left) (bR : b ∈ right) (ak : a ∈ kept) (bk : b ∈ kept) :
        ordered (fun u v => (W a).maps u v ∨ (W b).maps u v) := by
      by_contra hh
      rcases hc a aL b bR hh with ha | hb
      · exact (Finset.mem_sdiff.mp ha).2 ak
      · exact (Finset.mem_sdiff.mp hb).2 bk
    rcases Finset.mem_union.mp (included hi) with hiL | hiR <;>
      rcases Finset.mem_union.mp (included hj) with hjL | hjR
    · exact hSame left leftOK hiL hjL
    · exact hAcross i j hiL hjR hi hj p q p' q' (Or.inl hp) (Or.inr hq)
    · exact hAcross j i hjL hiR hj hi p q p' q' (Or.inr hp) (Or.inl hq)
    · exact hSame right rightOK hiR hjR

theorem minimum_cut_cost_is_cover_weight {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (left right sourceSide : Finset ι) (penalty : ℝ) (disjoint : Disjoint left right)
    (nonneg : ∀ i ∈ left ∪ right, 0 ≤ (W i).reward)
    (large : reward W (left ∪ right) < penalty)
    (minimum : ∀ S, cutCost W left right sourceSide penalty ≤ cutCost W left right S penalty) :
    let dropped := (left \ sourceSide) ∪ (right ∩ sourceSide)
    cover W left right dropped ∧ cutCost W left right sourceSide penalty = reward W dropped := by
  classical
  let L := left \ sourceSide
  let R := right ∩ sourceSide
  let n : ℕ := ∑ i ∈ left ∩ sourceSide,
    ((right \ sourceSide).filter (fun j => conflict (W i) (W j))).card
  have hr0 : 0 ≤ reward W L + reward W R := by
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i hi
    · exact nonneg i (Finset.mem_union_left _ (Finset.mem_sdiff.mp hi).1)
    · exact nonneg i (Finset.mem_union_right _ (Finset.mem_inter.mp hi).1)
  have refCut : cutCost W left right (left ∪ right) penalty = reward W right := by
    have hL : left \ (left ∪ right) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
    have hR : right \ (left ∪ right) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_right
    have hI : right ∩ (left ∪ right) = right := Finset.inter_eq_left.mpr Finset.subset_union_right
    simp [cutCost, hL, hR, hI, reward]
  have hAll : reward W right ≤ reward W (left ∪ right) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun i hi _ => nonneg i hi)
  have hCost : reward W L + reward W R + penalty * (n : ℝ) < penalty := by
    calc
      _ = cutCost W left right sourceSide penalty := rfl
      _ ≤ cutCost W left right (left ∪ right) penalty := minimum _
      _ = reward W right := refCut
      _ ≤ reward W (left ∪ right) := hAll
      _ < penalty := large
  have hPen : 0 ≤ penalty := by
    have hn : 0 ≤ reward W (left ∪ right) := Finset.sum_nonneg nonneg
    linarith
  have hn : n = 0 := by
    by_contra hh
    have hr : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh
    have hx := mul_le_mul_of_nonneg_left hr hPen
    nlinarith
  change cover W left right (L ∪ R) ∧ _ = _
  constructor
  · intro i hi j hj hc
    by_cases hs : i ∈ sourceSide
    · by_cases ht : j ∈ sourceSide
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hj, ht⟩))
      · exfalso
        have hCard : 0 < ((right \ sourceSide).filter (fun j => conflict (W i) (W j))).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hj, ht⟩, hc⟩⟩
        have hb : ((right \ sourceSide).filter (fun j => conflict (W i) (W j))).card ≤ n :=
          Finset.single_le_sum
            (f := fun i => ((right \ sourceSide).filter (fun j => conflict (W i) (W j))).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mpr ⟨hi, hs⟩)
        omega
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hs⟩))
  · have hDis : Disjoint L R := disjoint.mono
      (fun i hi => (Finset.mem_sdiff.mp hi).1) (fun i hi => (Finset.mem_inter.mp hi).1)
    change reward W L + reward W R + penalty * (n : ℝ) = reward W (L ∪ R)
    rw [hn]
    simp [reward, Finset.sum_union hDis]

theorem sharp_half_bound {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (left right chosen : Finset ι) (disjoint : Disjoint left right)
    (valid : ∀ i ∈ left ∪ right, (W i).valid)
    (leftOK : columnEmbedding W left) (rightOK : columnEmbedding W right)
    (chosenSub : chosen ⊆ left ∪ right)
    (optimal : ∀ H ⊆ left ∪ right, columnEmbedding W H → reward W H ≤ reward W chosen) :
    reward W (left ∪ right) / 2 ≤ reward W chosen ∧ reward W chosen ≤ reward W (left ∪ right) := by
  unfold reward at *
  have hL : left ⊆ left ∪ right := Finset.subset_union_left
  have hR : right ⊆ left ∪ right := Finset.subset_union_right
  have ha := optimal left hL leftOK
  have hb := optimal right hR rightOK
  rw [Finset.sum_union disjoint]
  refine ⟨by linarith, ?_⟩
  rw [← Finset.sum_union disjoint]
  exact Finset.sum_le_sum_of_subset_of_nonneg chosenSub (fun i hi _ => (valid i hi).2)

theorem one_column_sharp_witness :
    reward sharpWitness Finset.univ = 2 ∧
    (∃ H : Finset (Fin 2), columnEmbedding sharpWitness H ∧ reward sharpWitness H = 1) ∧
    ∀ H : Finset (Fin 2), columnEmbedding sharpWitness H → reward sharpWitness H ≤ 1 := by
  have hWeights (i : Fin 2) : (sharpWitness i).reward = 1 := by fin_cases i <;> rfl
  have hzero : columnEmbedding sharpWitness ({0} : Finset (Fin 2)) := by
    refine ⟨id, fun _ => id, strictMono_id, fun _ => strictMono_id, ?_⟩
    intro i hi p q hp
    simp at hi
    subst i
    have he := hp.2.2
    change q = p + 0 at he
    simpa using he.symm
  refine ⟨by simp [reward, hWeights, Fin.sum_univ_two], ⟨{0}, hzero, by simp [reward, hWeights]⟩, ?_⟩
  intro H hH
  have hNot : ¬ (0 ∈ H ∧ 1 ∈ H) := by
    rintro ⟨h0, h1⟩
    have hw := (per_row_feasibility sharpWitness H).mp hH 2
    have hm0 : unionMap sharpWitness H 2 0 0 := ⟨0, h0, rfl, by norm_num [Witness.maps, sharpWitness]⟩
    have hm1 : unionMap sharpWitness H 2 0 1 := ⟨1, h1, rfl, by norm_num [Witness.maps, sharpWitness]⟩
    exact (by decide : (0 : ℤ) ≠ 1) ((hw 0 0 0 1 hm0 hm1).1 rfl)
  by_cases h0 : (0 : Fin 2) ∈ H
  · have h1 : (1 : Fin 2) ∉ H := fun h => hNot ⟨h0, h⟩
    have he : H = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    simp [he, reward, hWeights]
  · by_cases h1 : (1 : Fin 2) ∈ H
    · have he : H = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [he, reward, hWeights]
    · have he : H = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      simp [he, reward]

private theorem finite_strict_rank (Q : Type*) [Finite Q] [PartialOrder Q] :
    ∃ f : Q → ℕ, Function.Injective f ∧ StrictMono f := by
  classical
  letI : Fintype (LinearExtension Q) := show Fintype Q from Fintype.ofFinite _
  let earlier (a : LinearExtension Q) := Finset.univ.filter (fun b => b < a)
  have hStrict : StrictMono (fun a : LinearExtension Q => (earlier a).card) := by
    intro a b hab
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hab⟩
    · intro he
      have h : a ∈ earlier b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      rw [← he] at h
      exact (lt_irrefl a) (Finset.mem_filter.mp h).2
  have hCopy : StrictMono (toLinearExtension : Q → LinearExtension Q) := by
    intro a b hab
    refine lt_of_le_of_ne (toLinearExtension.monotone hab.le) ?_
    intro he
    exact ne_of_lt hab he
  have hRankInj : Function.Injective (fun a : LinearExtension Q => (earlier a).card) :=
    hStrict.injective
  refine ⟨fun a => (earlier (toLinearExtension a)).card, ?_, hStrict.comp hCopy⟩
  intro a b hab
  exact hRankInj hab

theorem acyclic_quotient_gives_alignment {n : ℕ} (lengths : Fin n → ℕ)
    (E : Setoid (Position lengths)) :
    (∀ a : Quotient E, ¬ Relation.TransGen (succession lengths E) a a) ↔
    ∃ order : Quotient E → ℕ, Function.Injective order ∧
      ∀ a b, succession lengths E a b → order a < order b := by
  classical
  constructor
  · intro noCycles
    let Q := Quotient E
    let reach : Q → Q → Prop := Relation.TransGen (succession lengths E)
    let P : PartialOrder Q := {
      le a b := a = b ∨ reach a b
      lt a b := (a = b ∨ reach a b) ∧ ¬(b = a ∨ reach b a)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl _ := Or.inl rfl
      le_trans := by
        intro a b c hab hbc
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (hab.trans hbc)
      le_antisymm := by
        intro a b hab hba
        rcases hab with rfl | hab
        · rfl
        · rcases hba with h | h
          · exact h.symm
          · exact (noCycles a (hab.trans h)).elim
    }
    obtain ⟨f, hInj, hStrict⟩ := @finite_strict_rank Q (by dsimp [Q]; infer_instance) P
    refine ⟨f, hInj, ?_⟩
    intro a b h
    have hr : reach a b := Relation.TransGen.single h
    have hlt : @LT.lt Q P.toLT a b := by
      change (a = b ∨ reach a b) ∧ ¬(b = a ∨ reach b a)
      refine ⟨Or.inr hr, ?_⟩
      rintro (rfl | h)
      · exact noCycles _ hr
      · exact noCycles _ (hr.trans h)
    exact hStrict hlt
  · rintro ⟨order, _, h⟩ a ha
    have hPath {x y : Quotient E} (path : Relation.TransGen (succession lengths E) x y) :
        order x < order y := by
      induction path with
      | single hxy => exact h _ _ hxy
      | tail _ hyz ih => exact ih.trans (h _ _ hyz)
    exact (Nat.lt_irrefl _) (hPath ha)

end ConsistentOverlapChallenge
