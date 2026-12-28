module

public import SampledNetwork.Locality

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}


namespace Network

variable [DecidableEq V]

def live (N : Network V X) (s : V → V) (S : Finset X) :=
  univ.filter fun u => ∃ i ∈ S, N.Down s u (N.leaf i)

def emitted (N : Network V X) (s : V → V) (U B : Finset V) :=
  U.filter fun v => ∃ u ∈ B, N.switchArcs s u v

lemma part {B : Finset V} (hb : B ∈ N.blocks) (hx : x ∈ B) : N.block x = B := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp hb
  exact block_eq hx

lemma partition_count (N : Network V X) (U : Finset V) :
    ∑ B ∈ N.blocks, (U ∩ B).card = U.card := by
  have dis : (↑N.blocks : Set (Finset V)).PairwiseDisjoint (fun B => U ∩ B) := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro x ax bx
    exact ne ((part ha (mem_inter.mp ax).2).symm.trans (part hb (mem_inter.mp bx).2))
  have eq : N.blocks.biUnion (fun B => U ∩ B) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp h).1
    intro hx
    exact mem_biUnion.mpr ⟨_, N.block_in x, mem_inter.mpr ⟨hx, N.block_self x⟩⟩
  rw [← card_biUnion dis, eq]

omit [DecidableEq V] in
lemma live_iff : u ∈ N.live s S ↔ ∃ i ∈ S, N.Down s u (N.leaf i) := by simp [live]

omit [DecidableEq V] in
lemma emit_iff {U B : Finset V} :
    v ∈ N.emitted s U B ↔ v ∈ U ∧ ∃ u ∈ B, N.switchArcs s u v := mem_filter

namespace binary

variable (h : N.binary)
include h

lemma emission_count (hs : N.legalSwitch s) (U : Finset V) :
    ∑ B ∈ N.blocks, (N.emitted s U B).card = (U.erase N.root).card := by
  have dis : (↑N.blocks : Set (Finset V)).PairwiseDisjoint (N.emitted s U) := by
    intro A ha B hb ne
    apply disjoint_left.mpr
    intro x ax bx
    obtain ⟨_,u,hu,a⟩ := emit_iff.mp ax
    obtain ⟨_,v,hv,b⟩ := emit_iff.mp bx
    rw [← h.switched_unique a b] at hv
    exact ne ((part ha hu).symm.trans (part hb hv))
  rw [← card_biUnion dis]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hx
    obtain ⟨hu,u,_,a⟩ := emit_iff.mp he
    exact mem_erase.mpr ⟨fun eq => h.no_parent u (eq ▸ a.1),hu⟩
  intro hx
  obtain ⟨ne,hu⟩ := mem_erase.mp hx
  obtain eq|⟨u,_,a⟩ := (h.down_root hs x).cases_tail
  · exact (ne eq).elim
  exact mem_biUnion.mpr ⟨_,N.block_in u,emit_iff.mpr ⟨hu,u,N.block_self _,a⟩⟩

lemma base_emissions (s : V → V) (S : Finset X) (B : Finset V) :
    (((N.live s S \ S.image N.leaf) ∩ B).card) ≤ (N.emitted s (N.live s S) B).card := by
  let U := (N.live s S \ S.image N.leaf) ∩ B
  have move (x : ↥U) : ∃ y ∈ N.emitted s (N.live s S) B, N.switchArcs s x.val y := by
    obtain ⟨hl,hb⟩ := mem_inter.mp x.property
    obtain ⟨hx,no⟩ := mem_sdiff.mp hl
    obtain ⟨i,hi,r⟩ := live_iff.mp hx
    rcases r.cases_head with eq|⟨y,a,e⟩
    · exact (no (mem_image.mpr ⟨_,hi,eq.symm⟩)).elim
    exact ⟨y,emit_iff.mpr ⟨live_iff.mpr ⟨i,hi,e⟩,x.val,hb,a⟩,a⟩
  choose f hf af using move
  rw [← card_attach (s := U)]
  refine card_le_card_of_injOn f (fun x _ => hf x) ?_
  intro x _ y _ eq
  exact Subtype.ext (h.switched_unique (af x) (eq.symm ▸ af y))

lemma active_emissions (hs : N.legalSwitch s) {B : Finset V}
    (hb : B ∈ N.activeBlocks S) :
    (N.live s S ∩ B).card + 2 ≤ (N.emitted s (N.live s S) B).card := by
  obtain ⟨b, _, large⟩ := mem_filter.mp hb
  obtain ⟨u, _, rfl⟩ := mem_image.mp b
  obtain ⟨z,hz,entry⟩ := h.entry u
  let I := (N.live s S ∩ N.block u).erase z
  have sub : I ⊆ N.emitted s (N.live s S) (N.block u) := by
    intro x hx
    obtain ⟨ne, hi⟩ := mem_erase.mp hx
    obtain ⟨hel,he⟩ := mem_inter.mp hi
    rcases (entry s hs x he).cases_tail with eq|⟨v,rv,a⟩
    · exact (ne eq).elim
    have hv := h.internal (down_above rv) (.single a.1)
      (show x ∈ N.block z by rwa [block_eq hz])
    rw [block_eq hz] at hv
    exact emit_iff.mpr ⟨hel,v,hv,a⟩
  let O := N.selectedOutlets (N.block u) S
  have osub : O.image Prod.snd ⊆ N.emitted s (N.live s S) (N.block u) := by
    intro y hy
    obtain ⟨⟨x,y⟩, hh, rfl⟩ := mem_image.mp hy
    obtain ⟨hx,br,i,hi,ri⟩ := at_outlet.mp hh
    exact emit_iff.mpr ⟨live_iff.mpr ⟨i,hi,br.switched h hs ri⟩,x,hx,br.kept h hs⟩
  have inj : Set.InjOn Prod.snd (↑O : Set (V × V)) := by
    rintro ⟨a,b⟩ ha ⟨p,q⟩ hp (eq : b = q)
    subst q
    exact Prod.ext (((at_outlet.mp ha).2.1.unique h (at_outlet.mp hp).2.1.1).symm) rfl
  have dis : Disjoint I (O.image Prod.snd) := by
    apply disjoint_left.mpr
    intro y hi hy
    obtain ⟨⟨x,y⟩,o,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,b,_⟩ := at_outlet.mp o
    apply b.leaves h
    change y ∈ N.block x
    rw [block_eq hx]
    exact (mem_inter.mp (mem_erase.mp hi).2).2
  have bound := card_le_card (union_subset sub osub)
  rw [card_union_of_disjoint dis, card_image_of_injOn inj] at bound
  have low : (N.live s S ∩ N.block u).card - 1 ≤ I.card := by
    unfold I
    by_cases sz : z ∈ N.live s S ∩ N.block u
    · rw [card_erase_of_mem sz]
    rw [erase_eq_of_notMem sz]
    omega
  change 3 ≤ O.card at large
  omega

lemma active_count (S : Finset X) (hS : S.Nonempty) :
    (N.activeBlocks S).card ≤ (S.card - 1) / 2 := by
  obtain ⟨s,hs⟩ := N.choose_switch
  let U := N.live s S
  let L := S.image N.leaf
  have root : N.root ∈ U := by
    obtain ⟨i,hi⟩ := hS
    exact live_iff.mpr ⟨i,hi,h.down_root hs _⟩
  have sub : L ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact live_iff.mpr ⟨i,hi,.refl⟩
  have cnt : L.card = S.card := card_image_of_injective _ N.leaf.injective
  have estimate (B : Finset V) (_ : B ∈ N.blocks) :
      ((U \ L) ∩ B).card + (if B ∈ N.activeBlocks S then 2 else 0) ≤
        (N.emitted s U B).card := by
    split
    next hB =>
      exact le_trans (Nat.add_le_add_right
        (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))) _) (h.active_emissions hs hB)
    next => simpa using h.base_emissions s S B
  have sum := sum_le_sum estimate
  have eq : N.blocks.filter (· ∈ N.activeBlocks S) = N.activeBlocks S := by
    ext B
    simp [activeBlocks]
  rw [sum_add_distrib, N.partition_count, h.emission_count hs, card_erase_of_mem root,
    ← sum_filter, eq, sum_const, smul_eq_mul, card_sdiff_of_subset sub, cnt] at sum
  have pos := card_pos.mpr (show U.Nonempty from ⟨_,root⟩)
  omega

end binary
end Network

end

end SampledNetwork
