module

public import TripletMin.Structures

@[expose] public section
namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable
open Finset PartitionIE

variable {α : Type*} [DecidableEq α] {S A B : Finset α} {R T : Profile α}

omit [DecidableEq α] in
theorem triple_mono {t : Finset α × α} (h : IsTriple A t) (hA : A ⊆ S) :
    IsTriple S t := ⟨h.1.trans hA, h.2.1, hA h.2.2.1, h.2.2.2⟩

omit [DecidableEq α] in
theorem pair_nonempty {t : Finset α × α} (h : IsTriple S t) : t.1.Nonempty :=
  card_pos.mp (by rw [h.2.1]; decide)

theorem branch_mem (hA : A ⊆ S) (ht : ∀ t ∈ T, IsTriple A t)
    {t : Finset α × α} (h : t ∈ branch S A T) :
    IsTriple S t ∧ t.1 ⊆ A ∧ (t.2 ∈ A → t ∈ T) := by
  rcases mem_union.mp h with hi | he
  · exact ⟨triple_mono (ht _ hi) hA, (ht _ hi).1, fun _ => hi⟩
  obtain ⟨hp, hz⟩ := mem_product.mp he
  obtain ⟨hp, hc⟩ := mem_powersetCard.mp hp
  obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
  exact ⟨⟨hp.trans hA, hc, hz, fun he => hn (hp he)⟩, hp,
    fun e => (hn e).elim⟩

theorem tree_legal (ht : Tree S T) : ∀ t ∈ T, IsTriple S t := by
  induction ht with
  | leaf x => simp
  | root hs sp sub ih =>
    intro t ht
    obtain ⟨A, hA, ha⟩ := mem_biUnion.mp ht
    exact (branch_mem (sp.1 A hA).2.1 (ih A hA) ha).1

theorem branch_card (hA : A ⊆ S) (h : Tree A T) :
    (branch S A T).card = T.card + A.card.choose 2 * (S.card - A.card) := by
  have disj : Disjoint T (A.powersetCard 2 ×ˢ (S \ A)) := by
    apply disjoint_left.mpr
    intro t ht he
    exact (mem_sdiff.mp (mem_product.mp he).2).2 (tree_legal h _ ht).2.2.1
  rw [branch, card_union_of_disjoint disj, card_product, card_powersetCard,
    card_sdiff_of_subset hA]

theorem root_count {K : Finset (Finset α)} {f : Finset α → Profile α}
    (sp : Split S K) (sub : ∀ A ∈ K, Tree A (f A)) :
    (display S K f).card = ∑ A ∈ K, fee S (fun A => (f A).card) A := by
  have disj : (K : Set (Finset α)).PairwiseDisjoint (fun A => branch S A (f A)) := by
    intro A hA B hB hn
    apply disjoint_left.mpr
    intro t ht hu
    have ha := branch_mem (sp.1 A hA).2.1 (tree_legal (sub A hA)) ht
    have hb := branch_mem (sp.1 B hB).2.1 (tree_legal (sub B hB)) hu
    obtain ⟨x, hx⟩ := pair_nonempty ha.1
    exact disjoint_left.mp (sp.2.1 hA hB hn) (ha.2.1 hx) (hb.2.1 hx)
  rw [display, card_biUnion disj]
  exact sum_congr rfl fun A hA => branch_card (sp.1 A hA).2.1 (sub A hA)

theorem same_child {K : Finset (Finset α)} (sp : Split S K)
    (ha : A ∈ K) (hb : B ∈ K) {x : α} (hx : x ∈ A) (hy : x ∈ B) : A = B := by
  by_contra ne
  exact disjoint_left.mp (sp.2.1 ha hb ne) hx hy

theorem triple_unique (ht : Tree S T) :
    Set.InjOn (fun t : Finset α × α => insert t.2 t.1) (T : Set (Finset α × α)) := by
  induction ht with
  | leaf x => intro t h; exact (notMem_empty _ h).elim
  | @root S K f hs sp sub ih =>
    intro t h u g eq
    change insert t.2 t.1 = insert u.2 u.1 at eq
    obtain ⟨A, ha, hA⟩ := mem_biUnion.mp h
    obtain ⟨B, hb, hB⟩ := mem_biUnion.mp g
    have ta := branch_mem (sp.1 A ha).2.1 (tree_legal (sub A ha)) hA
    have ub := branch_mem (sp.1 B hb).2.1 (tree_legal (sub B hb)) hB
    obtain ⟨x, hx, hn⟩ := exists_mem_ne (by rw [ta.1.2.1]; decide : 1 < t.1.card) u.2
    have hx' : x ∈ insert u.2 u.1 := eq ▸ mem_insert_of_mem hx
    have ab := same_child sp ha hb (ta.2.1 hx) (ub.2.1 ((mem_insert.mp hx').resolve_left hn))
    subst B
    by_cases e : t.2 = u.2
    · have he := congrArg (fun Z : Finset α => Z.erase t.2) eq
      rw [erase_insert ta.1.2.2.2, e, erase_insert ub.1.2.2.2] at he
      exact Prod.ext he e
    · have ht : t.2 ∈ insert u.2 u.1 := eq ▸ mem_insert_self _ _
      have hu : u.2 ∈ insert t.2 t.1 := eq.symm ▸ mem_insert_self _ _
      exact ih A ha (ta.2.2 (ub.2.1 ((mem_insert.mp ht).resolve_left e)))
        (ub.2.2 (ta.2.1 ((mem_insert.mp hu).resolve_left (Ne.symm e)))) eq

theorem resolution_bound (ht : Tree S T) : T.card ≤ S.card.choose 3 := by
  have h : T.image (fun t => insert t.2 t.1) ⊆ S.powersetCard 3 := by
    intro A ha
    obtain ⟨t, he, rfl⟩ := mem_image.mp ha
    have h := tree_legal ht _ he
    exact mem_powersetCard.mpr ⟨insert_subset h.2.2.1 h.1, by
      rw [card_insert_of_notMem h.2.2.2, h.2.1]⟩
  simpa only [card_image_of_injOn (triple_unique ht), card_powersetCard] using
    card_le_card h

theorem root_feasible {K : Finset (Finset α)} {f : Finset α → Profile α}
    (sp : Split S K) (sub : ∀ A ∈ K, Tree A (f A)) :
    onSet R S ⊆ display S K f ↔
      ∀ A ∈ K, Unsplittable R S A ∧ onSet R A ⊆ f A := by
  constructor
  · intro h A ha
    constructor
    · intro t ht x hx y hy
      obtain ⟨B, hb, hB⟩ := mem_biUnion.mp (h ht)
      have pair := (branch_mem (sp.1 B hb).2.1 (tree_legal (sub B hb)) hB).2.1
      constructor
      · intro hxa
        rw [same_child sp ha hb hxa (pair hx)]
        exact pair hy
      · intro hya
        rw [same_child sp ha hb hya (pair hy)]
        exact pair hx
    · intro t ht
      obtain ⟨hr, hi⟩ := mem_filter.mp ht
      have hg := h (mem_filter.mpr ⟨hr, triple_mono hi (sp.1 A ha).2.1⟩)
      obtain ⟨B, hb, hB⟩ := mem_biUnion.mp hg
      have dg := branch_mem (sp.1 B hb).2.1 (tree_legal (sub B hb)) hB
      obtain ⟨x, hx⟩ := pair_nonempty hi
      have e := same_child sp ha hb (hi.1 hx) (dg.2.1 hx)
      subst B
      exact dg.2.2 hi.2.2.1
  · intro h t ht
    obtain ⟨hr, hi⟩ := mem_filter.mp ht
    obtain ⟨x, hx⟩ := pair_nonempty hi
    have hxs := hi.1 hx
    rw [← sp.2.2] at hxs
    obtain ⟨A, ha, hxa⟩ := mem_biUnion.mp hxs
    have hin : t.1 ⊆ A := fun y hy => ((h A ha).1 t ht x hx y hy).mp hxa
    refine mem_biUnion.mpr ⟨A, ha, mem_union.mpr ?_⟩
    by_cases hz : t.2 ∈ A
    · exact Or.inl ((h A ha).2 (mem_filter.mpr ⟨hr, hin, hi.2.1, hz, hi.2.2.2⟩))
    · exact Or.inr (mem_product.mpr ⟨mem_powersetCard.mpr ⟨hin, hi.2.1⟩,
        mem_sdiff.mpr ⟨hi.2.2.1, hz⟩⟩)

end
end TripletMin
