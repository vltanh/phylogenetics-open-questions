module

public import StarGuide.Padding

@[expose] public section
namespace StarGuide

noncomputable section

open Finset

open scoped Classical

variable {X : Type} {n d : ℕ} (A : Placement X n) (w : Words X n) (x y : X)

theorem occupied_size :
    (occupied A x).card = n := by
  simp [occupied, card_image_of_injective _ (A.mono x).injective]

theorem hits_size :
    (hits A w x).card = (w x).card := by
  exact card_image_of_injective _ (A.mono x).injective

theorem hits_occupied :
    hits A w x ⊆ occupied A x := by
  exact image_mono _ (subset_univ _)

theorem bit_one (i : Fin A.width) :
    bit A w x i = some true ↔ i ∈ hits A w x := by
  by_cases h : i ∈ hits A w x
  · simp [bit,hits_occupied A w x h,h]
  · simp [bit,h]

theorem bit_gap (i : Fin A.width) :
    bit A w x i = none ↔ i ∉ occupied A x := by
  simp [bit]

theorem unit_eq_sum :
    unitCost A w x y = ∑ i, if bit A w x i = bit A w y i then 0 else 1 := by
  have h (i : Fin A.width) :
      (if bit A w x i = bit A w y i then (0 : ℤ) else 1) =
        if bit A w x i ≠ bit A w y i then 1 else 0 := by
    split_ifs <;> simp_all
  simp_rw [h]
  rw [sum_boole]
  unfold unitCost mismatches
  congr 2
  ext i
  simp [mem_selected]

theorem diff_lower (u v : Finset (Fin A.width))
    (h : ∀ i, bit A w x i = bit A w y i → (i ∈ u ↔ i ∈ v)) :
    (u \ v).card + (v \ u).card ≤ (mismatches A w x y).card := by
  have hd : Disjoint (u \ v) (v \ u) := by
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro i hi
  rw [mismatches,mem_selected]
  intro he
  rcases mem_union.mp hi with h' | h'
  · exact (mem_sdiff.mp h').2 ((h i he).mp (mem_sdiff.mp h').1)
  · exact (mem_sdiff.mp h').2 ((h i he).mpr (mem_sdiff.mp h').1)

theorem gap_lower :
    2 * (occupied A x \ occupied A y).card ≤ (mismatches A w x y).card := by
  have h := diff_lower A w x y (occupied A x) (occupied A y) (by
    intro i he
    apply not_iff_not.mp
    rw [← bit_gap, ← bit_gap, he])
  have hs := card_sdiff_comm ((occupied_size A x).trans (occupied_size A y).symm)
  omega

theorem hit_lower :
    (hits A w x \ hits A w y).card + (hits A w y \ hits A w x).card ≤
      (mismatches A w x y).card := by
  apply diff_lower
  intro i he
  rw [← bit_one, ← bit_one, he]

theorem before_count (i : Fin n) :
    ((occupied A x).filter (fun j => j < A.col x i)).card = i.val := by
  unfold occupied
  rw [filter_image, card_image_of_injective _ (A.mono x).injective, ← Fin.card_Iio i]
  congr 1
  ext j
  simp [(A.mono x).lt_iff_lt]

theorem shift_count {i j : Fin n} (h : A.col x i = A.col y j) :
    j.val ≤ (occupied A y \ occupied A x).card + i.val := by
  let b := fun k : Fin A.width => k < A.col x i
  have hsub : (occupied A y).filter b ⊆
      (occupied A y \ occupied A x) ∪ (occupied A x).filter b := by
    intro k hk
    obtain ⟨hk,hb⟩ := mem_filter.mp hk
    by_cases h' : k ∈ occupied A x
    · exact mem_union_right _ (mem_filter.mpr ⟨h',hb⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,h'⟩)
  have hh := (card_le_card hsub).trans (card_union_le _ _)
  dsimp only [b] at hh
  rw [before_count, h, before_count] at hh
  exact hh

theorem small_shift (hw : apart d w) (hg : (occupied A x \ occupied A y).card < d)
    {i j : Fin n} (hi : i ∈ w x) (hj : j ∈ w y) (he : A.col x i = A.col y j) :
    i = j := by
  have hs := card_sdiff_comm ((occupied_size A x).trans (occupied_size A y).symm)
  rcases lt_trichotomy i j with h | h | h
  · have hm := hw.2 x y i hi j hj h
    have hc := shift_count A x y he
    omega
  · exact h
  · have hm := hw.2 y x j hj i hi h
    have hc := shift_count A y x he.symm
    omega

theorem hit_inter (hw : apart d w) (hg : (occupied A x \ occupied A y).card < d) :
    (hits A w x ∩ hits A w y).card ≤ (w x ∩ w y).card := by
  have h : hits A w x ∩ hits A w y ⊆ (w x ∩ w y).image (A.col x) := by
    intro k hk
    obtain ⟨hu,hv⟩ := mem_inter.mp hk
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hu
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hv
    have he := small_shift A w x y hw hg hi hj (hi'.trans hj'.symm)
    exact mem_image.mpr ⟨i,mem_inter.mpr ⟨hi,he.symm ▸ hj⟩,hi'⟩
  exact (card_le_card h).trans card_image_le

theorem ham_formula :
    ham w x y = (↑(w x).card : ℤ) + (w y).card - 2 * (w x ∩ w y).card := by
  have h := card_sdiff_add_card_inter (w x) (w y)
  have k := card_sdiff_add_card_inter (w y) (w x)
  rw [inter_comm] at k
  unfold ham
  omega

theorem aligned_lower (hw : apart d w) :
    ham w x y ≤ unitCost A w x y := by
  unfold unitCost
  rw [ham_formula]
  by_cases hg : (occupied A x \ occupied A y).card < d
  · have hi := hit_inter A w x y hw hg
    have hx := card_sdiff_add_card_inter (hits A w x) (hits A w y)
    have hy := card_sdiff_add_card_inter (hits A w y) (hits A w x)
    rw [hits_size] at hx
    rw [inter_comm, hits_size] at hy
    have h := hit_lower A w x y
    omega
  · have hx := hw.1 x
    have hy := hw.1 y
    have h := gap_lower A w x y
    omega

theorem equal_columns (h : occupied A x = occupied A y) :
    A.col x = A.col y := by
  funext i
  have hi : A.col x i ∈ occupied A y := by
    rw [← h]
    exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j,_,he⟩ := mem_image.mp hi
  have hx := shift_count A y x he
  have hy := shift_count A x y he.symm
  simp [h] at hx hy
  have hij : i = j := by omega
  subst j
  exact he.symm

theorem zero_stem (h : w x = ∅) (hm : unitCost A w x y ≤ ham w x y) :
    A.col x = A.col y := by
  have hs : hits A w y ⊆ mismatches A w x y := by
    intro i hi
    rw [mismatches,mem_selected,(bit_one A w y i).mpr hi]
    simp [bit_one, hits, h]
  rw [ham,h] at hm
  simp only [empty_sdiff,card_empty,Nat.cast_zero,sdiff_empty,zero_add,unitCost] at hm
  have he := eq_of_subset_of_card_le hs (by rw [hits_size]; omega)
  apply equal_columns
  refine eq_of_subset_of_card_le ?_ (by rw [occupied_size,occupied_size])
  intro i hi
  by_contra hx
  have hg : i ∈ mismatches A w x y := by
    rw [mismatches,mem_selected,(bit_gap A w y i).mpr hx]
    simp [bit_gap,hi]
  rw [← he] at hg
  exact hx (hits_occupied A w y hg)

theorem ungapped_eq (h : A.col x = A.col y) :
    unitCost A w x y = ham w x y := by
  have he : mismatches A w x y = ((w x \ w y) ∪ (w y \ w x)).image (A.col x) := by
    ext i
    by_cases hi : ∃ j, A.col x j = i
    · obtain ⟨j,rfl⟩ := hi
      by_cases hx : j ∈ w x <;> by_cases hy : j ∈ w y <;>
        simp [mismatches,mem_selected,bit,occupied,hits,← h,(A.mono x).injective.eq_iff,hx,hy]
    · have hm (s : Finset (Fin n)) : i ∉ s.image (A.col x) := by
        intro hh
        obtain ⟨j,_,hj⟩ := mem_image.mp hh
        exact hi ⟨j,hj⟩
      simp [mismatches,mem_selected,bit,occupied,hits,← h,hm,hi]
  have hd : Disjoint (w x \ w y) (w y \ w x) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  rw [unitCost,he,card_image_of_injective _ (A.mono x).injective,
    card_union_of_disjoint hd,Nat.cast_add]
  rfl
theorem packed_eq :
    unitCost (packed X n) w x y = ham w x y := by
  exact ungapped_eq _ _ _ _ rfl

end

end StarGuide
