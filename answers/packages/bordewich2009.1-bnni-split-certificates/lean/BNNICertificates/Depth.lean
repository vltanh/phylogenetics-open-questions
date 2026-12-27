module
public import BNNICertificates.Lift
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

namespace Ports
variable {k : ℕ} (P : Ports n k)

theorem edge_count (h : binary n F) (a : P.Refines F) (p : Side → Prop) [DecidablePred p] :
    (F.filter p).card = ((P.view F).filter (fun t => p (P.expand t))).card +
      ∑ i ∈ «universe» k, ((P.fringe F i).filter p).card := by
  have bound (q : Side → Prop) [DecidablePred q] :
      (F.filter q).card ≤ ((P.view F).filter (fun t => q (P.expand t))).card +
        ∑ i ∈ «universe» k, ((P.fringe F i).filter q).card := by
    have inc : F.filter q ⊆
        ((P.view F).filter (fun t => q (P.expand t))).image P.expand ∪
        («universe» k).biUnion (fun i => (P.fringe F i).filter q) := by
      intro s hs
      obtain ⟨u,v⟩ := mem_filter.mp hs
      rcases a s u with m|m
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp m
        exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨ht,v⟩))
      obtain ⟨i,hi,r⟩ := mem_biUnion.mp m
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨r,v⟩⟩)
    exact (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_biUnion_le))
  have x := bound p
  have y := bound (fun t => ¬ p t)
  have u := card_filter_add_card_filter_not (s := F) p
  have v := card_filter_add_card_filter_not (s := P.view F) (fun t => p (P.expand t))
  have r := sum_congr (s₁ := «universe» k) rfl fun i _ =>
    card_filter_add_card_filter_not (s := P.fringe F i) p
  rw [sum_add_distrib] at r
  have c := P.size h a
  rw [← c.2.1,c.2.2.1] at r
  rw [h.2.1] at u
  rw [c.1.2.1] at v
  have d := P.count (Subset.refl («universe» k))
  rw [expand,P.union,«universe»,«universe»,card_range,card_range] at d
  have := P.many
  have := h.1
  omega

theorem is_split (h : binary n F) (hi : i ∈ «universe» k) {x y : ℕ}
    (hx : x ∈ «universe» n) (hy : y ∈ «universe» n)
    (out : y ∉ P.block i) :
    ((P.fringe F i).filter (fun s => ¬ (x ∈ s ↔ y ∈ s))).card =
      ((P.dirs F i).filter (fun s => x ∈ s)).card := by
  rw [dirs,filter_image,card_image_iff.mpr
    ((P.fringe_data h hi).2.2.mono (filter_subset _ _))]
  congr 1
  apply filter_congr
  intro t ht
  have u : y ∉ P.side i t := fun m => out ((mem_filter.mp ht).2 m)
  by_cases e : t ⊆ P.block i
  · simp only [side,e,ite_true] at u
    simp [side,e,u]
  simp only [side,e,ite_false,mem_sdiff,hy,true_and,not_not] at u
  simp [side,hx,u,e]

theorem cross_weight (h : binary n F) (a : P.Refines F) (hi : i ∈ «universe» k)
    (hj : j ∈ «universe» k) (ne : i ≠ j) {x y} (hx : x ∈ P.block i) (hy : y ∈ P.block j) :
    weight F x y = mass (P.dirs F i) x * mass (P.dirs F j) y * weight (P.view F) i j := by
  let f := fun u => ((P.fringe F u).filter fun t => ¬ (x ∈ t ↔ y ∈ t)).card
  let g := fun u z => ((P.dirs F u).filter fun t => z ∈ t).card
  have xn := P.part hi hx
  have yn := P.part hj hy
  have sum : (∑ l ∈ «universe» k, f l) = g i x + g j y := by
    have sub : ({i,j} : Side) ⊆ «universe» k := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    rw [← sum_subset sub (f := f) (by
      intro l hl hm
      simp only [mem_insert,mem_singleton,not_or] at hm
      have u := disjoint_right.mp (P.separate _ hl _ hj hm.2) hy
      have v := disjoint_right.mp (P.separate _ hl _ hi hm.1) hx
      unfold f
      rw [P.is_split h hl xn yn u]
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro t ht
      obtain ⟨t1,t2⟩ := mem_filter.mp ht
      exact v (((P.fringe_data h hl).1.1 t t1).1 t2))]
    rw [sum_pair ne]
    congr 1
    · exact P.is_split h hi xn yn (disjoint_right.mp (P.separate _ hi _ hj ne) hy)
    unfold f
    simp_rw [show ∀ t : Side, (x ∈ t ↔ y ∈ t) = (y ∈ t ↔ x ∈ t) from fun _ => propext Iff.comm]
    exact P.is_split h hj yn xn (disjoint_left.mp (P.separate _ hi _ hj ne) hx)
  have eq := P.edge_count h a (fun t => ¬ (x ∈ t ↔ y ∈ t))
  have inner : (P.view F).filter (fun t => ¬ (x ∈ P.expand t ↔ y ∈ P.expand t)) =
      (P.view F).filter (fun t => ¬ (i ∈ t ↔ j ∈ t)) := by
    apply filter_congr
    intro t ht
    have ts := (P.mem_view.mp ht).1.1
    rw [P.test ts hi hx,P.test ts hj hy]
  rw [inner,sum] at eq
  simp only [weight,mass,eq,← one_div_pow,← pow_add]
  unfold g
  ring

end Ports
end BNNICertificates
