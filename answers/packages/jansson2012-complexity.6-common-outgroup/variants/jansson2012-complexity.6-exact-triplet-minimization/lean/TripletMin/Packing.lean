module

public import TripletMin.Components

@[expose] public section
namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset PartitionIE

variable {α : Type*} [DecidableEq α] {S A B : Finset α} {R T : Profile α}

omit [DecidableEq α] in
theorem extend_cell (h : A ⊆ S) {x y : α} (hx : x ∈ A)
    (hy : y ∈ cell R A x) : cell R S x = cell R S y := by
  have e : y ∈ cell R S x := by
    refine mem_filter.mpr ⟨h (mem_filter.mp hy).1, fun B hb => (mem_filter.mp hy).2 _ ?_⟩
    intro t ht
    have g := mem_filter.mp ht
    exact hb t (mem_filter.mpr ⟨g.1, triple_mono g.2 h⟩)
  exact cells_eq (own_cell (h hx)) (mem_filter.mpr
    ⟨h hx, fun _ hc => ((mem_filter.mp e).2 _ hc).symm⟩)

theorem extend_bound (R : Profile α) (h : A ⊆ S) :
    (A.image (cell R S)).card ≤ (cells R A).card := by
  let g := fun U : Finset α => U.biUnion (cell R S)
  have b : A.image (cell R S) ⊆ (cells R A).image g := by
    intro B hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨cell R A x, mem_image_of_mem _ hx, ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
      rwa [extend_cell h hx hy]
    · intro hz
      exact mem_biUnion.mpr ⟨x, own_cell hx, hz⟩
  exact (card_le_card b).trans card_image_le

theorem cells_union (R : Profile α) (A B : Finset α) :
    (cells R (A ∪ B)).card ≤ (cells R A).card + (cells R B).card := by
  unfold cells
  rw [image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (extend_bound R subset_union_left)
    (extend_bound R subset_union_right))

theorem work_union (R : Profile α) (A B : Finset α) :
    componentWork (A ∪ B) (fun Z => (cells R Z).card) ≤
      componentWork A (fun Z => (cells R Z).card) *
      componentWork B (fun Z => (cells R Z).card) := by
  let w := fun Z => (2 : ℝ) ^ (cells R Z).card
  let g := fun p : Finset α × Finset α => p.1 ∪ p.2
  let K := A.powerset ×ˢ B.powerset
  have sub : (A ∪ B).powerset ⊆ K.image g := by
    intro Z hz
    refine mem_image.mpr ⟨(Z ∩ A, Z ∩ B), mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩, ?_⟩
    exact (inter_union_distrib_left Z A B).symm.trans
      (inter_eq_left.mpr (mem_powerset.mp hz))
  calc
    componentWork (A ∪ B) (fun Z => (cells R Z).card) ≤ ∑ Z ∈ K.image g, w Z :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => pow_nonneg (by norm_num) _)
    _ ≤ ∑ p ∈ K, w (g p) :=
      sum_image_le_of_nonneg fun _ _ => pow_nonneg (by norm_num) _
    _ ≤ ∑ p ∈ K, w p.1 * w p.2 := by
      apply sum_le_sum
      intro p _
      unfold w g
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (cells_union R _ _)
    _ = _ := by
      simp only [K, w, sum_product, componentWork, sum_mul, mul_sum]
      exact sum_comm

theorem local_work (R : Profile α) (S : Finset α) :
    componentWork S (fun Z => (cells R Z).card) ≤ 3 ^ S.card :=
  finite_work_bound _ _ (fun _ _ => card_image_le)

theorem work_triple {t : Finset α × α} (ht : t ∈ R) (h : IsTriple S t)
    (hs : S.card = 3) : componentWork S (fun Z => (cells R Z).card) ≤ 23 := by
  have low : (cells R S).card < S.card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro eq
    have inj : Set.InjOn (cell R S) (S : Set α) := injOn_of_card_image_eq eq
    obtain ⟨x, hx⟩ := pair_nonempty h
    obtain ⟨y, hy, ne⟩ := exists_mem_ne (by rw [h.2.1]; decide : 1 < t.1.card) x
    have hx' : x ∈ cell R S y := mem_filter.mpr
      ⟨h.1 hx, fun _ ha => ha t (mem_filter.mpr ⟨ht, h⟩) _ hy _ hx⟩
    exact ne (inj (h.1 hy) (h.1 hx) (cells_eq hx' (own_cell (h.1 hx))))
  have all := subset_weight_sum S
  have mem := mem_powerset_self S
  unfold componentWork
  rw [← add_sum_erase _ _ mem] at all ⊢
  have rem : (∑ Z ∈ S.powerset.erase S, (2 : ℝ) ^ (cells R Z).card) ≤
      ∑ Z ∈ S.powerset.erase S, (2 : ℝ) ^ Z.card :=
    sum_le_sum fun _ _ => pow_le_pow_right₀ (by norm_num) card_image_le
  have full : (2 : ℝ) ^ (cells R S).card ≤ 2 ^ 2 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [hs] at all
  linarith

theorem packing_bound {P : Finset (Finset α)}
    (hp : ∀ Z ∈ P, Z ⊆ S ∧ Z.card = 3 ∧ ∃ t ∈ R, IsTriple Z t)
    (hd : (P : Set (Finset α)).PairwiseDisjoint id) :
    componentWork S (fun Z => (cells R Z).card) ≤
      (23 : ℝ) ^ P.card * 3 ^ (S.card - 3 * P.card) := by
  induction P using Finset.induction_on generalizing S with
  | empty => simpa using local_work R S
  | @insert A P ha ih =>
    obtain ⟨hsub, hs, t, ht, he⟩ := hp A (mem_insert_self _ _)
    have hrem (B : Finset α) (hb : B ∈ P) :
        B ⊆ S \ A ∧ B.card = 3 ∧ ∃ t ∈ R, IsTriple B t := by
      have h := hp B (mem_insert_of_mem hb)
      have ne : B ≠ A := by rintro rfl; contradiction
      have dis := hd (mem_insert_of_mem hb) (mem_insert_self _ _) ne
      exact ⟨fun x hx => mem_sdiff.mpr ⟨h.1 hx, disjoint_left.mp dis hx⟩, h.2⟩
    have ds : (P : Set (Finset α)).PairwiseDisjoint id :=
      fun _ hB _ hC n => hd (mem_insert_of_mem hB) (mem_insert_of_mem hC) n
    have hle := work_union R A (S \ A)
    rw [union_sdiff_of_subset hsub] at hle
    have nn : 0 ≤ componentWork (S \ A) (fun Z => (cells R Z).card) :=
      sum_nonneg fun _ _ => pow_nonneg (by norm_num) _
    refine hle.trans ((mul_le_mul (work_triple ht he hs) (ih hrem ds) nn (by norm_num)).trans ?_)
    rw [card_insert_of_notMem ha, card_sdiff_of_subset hsub, hs, pow_succ]
    rw [show S.card - 3 - 3 * P.card = S.card - 3 * (P.card + 1) by omega]
    exact le_of_eq (by ring)

end
end TripletMin
