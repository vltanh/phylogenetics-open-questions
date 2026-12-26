module

public import SplitRecall.Hierarchy

open scoped Classical

@[expose] public section

namespace SplitRecall.Shape

open Finset


variable {α : Type*} [DecidableEq α]
variable {X Y A B C D J : Finset α} {S T : Clades α} {x y : α}


omit [DecidableEq α] in
theorem singleton_size (t : Tree X S) (h : X.card = 1) : S = {X} := by
  ext A
  rw [mem_singleton]
  constructor
  · intro ha
    exact eq_of_subset_of_card_le (t.sub _ ha) (by rw [h]; exact card_pos.mpr (t.pos _ ha))
  rintro rfl; exact t.top

theorem tree_size (t : Tree X S) : S.card + 1 ≤ 2 * X.card := by
  induction e : X.card using Nat.strong_induction_on generalizing X S with
  | ind n ih =>
    by_cases one : X.card = 1
    · rw [singleton_size t one,card_singleton]
      omega
    obtain ⟨x,hx⟩ := t.pos _ t.top
    have h := card_pos.mpr (show X.Nonempty from ⟨_,hx⟩)
    have z := card_erase_of_mem hx
    have u := ih _ (by omega : (X.erase x).card < n) (t.dropped (by omega) x) rfl
    by_cases c : ∃ J, Duplicate x S J
    · obtain ⟨J,d⟩ := c
      have g := collision_count t hx d
      omega
    have g := no_collision t hx c
    omega

structure Full (X : Finset α) (S : Clades α) : Prop extends Tree X S where
  size : S.card + 1 = 2 * X.card

theorem Full.reduced (f : Full X S) (hx : x ∈ X) (k : 2 ≤ X.card) :
    Full (X.erase x) (drop x S) ∧ ∃ J, Duplicate x S J := by
  have t := f.toTree.dropped k x
  have l := tree_size t
  have a := card_erase_of_mem hx
  have b := f.size
  by_cases d : ∃ J, Duplicate x S J
  · obtain ⟨J,d⟩ := d
    have c := collision_count f.toTree hx d
    exact ⟨⟨t,by omega⟩,J,d⟩
  have c := no_collision f.toTree hx d
  omega

structure Bottom (S : Clades α) (C : Finset α) : Prop where
  mem : C ∈ S
  size : 2 ≤ C.card
  small : ∀ A ∈ S, A ⊆ C → 2 ≤ A.card → C ⊆ A

omit [DecidableEq α] in
theorem bottom_exists (t : Tree X S) (k : 2 ≤ X.card) : ∃ C, Bottom S C := by
  let U := S.filter (fun C => 2 ≤ C.card)
  obtain ⟨a,ha,l⟩ := exists_min_image U Finset.card ⟨_,mem_filter.mpr ⟨t.top,k⟩⟩
  obtain ⟨h,z⟩ := mem_filter.mp ha
  refine ⟨a,h,z,fun A ha sub sz => ?_⟩
  exact (eq_of_subset_of_card_le sub (l A (mem_filter.mpr ⟨ha,sz⟩))).symm.subset

theorem Duplicate.inside (t : Tree X S) (d : Duplicate x S J)
    (hc : C ∈ S) (hx : x ∈ C) (k : 2 ≤ C.card) : J ⊆ C.erase x :=
  d.under t hc hx (top_ne k _)

theorem Bottom.pair (b : Bottom S C) (hx : x ∈ C) (two : C.card = 2) (t : Tree X S) :
    Duplicate x S (C.erase x) := by
  refine ⟨notMem_erase _ _,?_,by rw [insert_erase hx]; exact b.mem⟩
  obtain ⟨y,eq⟩ := card_eq_one.mp (show (C.erase x).card=1 by rw [card_erase_of_mem hx,two])
  have k := mem_erase.mp (show y ∈ C.erase x from eq.symm ▸ mem_singleton_self y)
  rw [eq]
  exact t.tip _ (t.sub _ b.mem k.2)

theorem Bottom.large (b : Bottom S C) (hx : x ∈ C) (three : 3 ≤ C.card) (t : Tree X S) :
    ¬ ∃ J, Duplicate x S J := by
  rintro ⟨J,d⟩
  have sub := d.inside t b.mem hx b.size
  have j := Subset.trans sub (erase_subset _ _)
  have h := card_pos.mpr (t.pos J d.2.1)
  have z : 2 ≤ (insert x J).card := by rw [card_insert_of_notMem d.1]; omega
  have e := b.small _ d.2.2 (insert_subset hx j) z
  have k := card_le_card e
  rw [card_insert_of_notMem d.1] at k
  exact d.1 (b.small _ d.2.1 j (by omega) hx)

theorem Bottom.dropped (_t : Tree X S) (b : Bottom S C) (hx : x ∈ C) (three : 3 ≤ C.card) :
    Bottom (drop x S) (C.erase x) := by
  refine ⟨mem_image_of_mem _ (mem_erase.mpr ⟨top_ne b.size _,b.mem⟩),
    by rw [card_erase_of_mem hx]; omega,?_⟩
  intro A h sub k
  obtain ⟨D,hd,rfl⟩ := mem_image.mp h
  have j : D ⊆ C := by
    intro y hy
    by_cases e : y=x
    · exact e.symm ▸ hx
    exact (mem_erase.mp (sub (mem_erase.mpr ⟨e,hy⟩))).2
  exact erase_subset_erase _ (b.small D (mem_erase.mp hd).2 j (k.trans (card_le_card
    (erase_subset _ _))))

theorem Bottom.capacity (t : Tree X S) (b : Bottom S C) :
    S.card + C.card ≤ 2 * X.card + 1 := by
  induction e : C.card using Nat.strong_induction_on generalizing S X C with
  | ind n ih =>
    have z := tree_size t
    by_cases three : 3 ≤ C.card
    · obtain ⟨x,hx⟩ := t.pos _ b.mem
      have xx := t.sub _ b.mem hx
      have u := card_erase_of_mem hx
      have v := card_erase_of_mem xx
      have w := no_collision t xx (b.large hx three t)
      have h := ih _ (by omega : (C.erase x).card < n)
        (t.dropped (b.size.trans (card_le_card (t.sub _ b.mem))) x)
        (b.dropped t hx three) rfl
      omega
    omega

end SplitRecall.Shape
