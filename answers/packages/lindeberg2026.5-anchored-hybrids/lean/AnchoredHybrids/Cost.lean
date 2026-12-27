module

public import AnchoredHybrids.Block
public import AnchoredHybrids.SizeDefs

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

lemma block_peer (hb : Biconnected g S) (hx : x ∈ S) (hy : y ∈ S) :
    Together g x y := by
  intro P h hp hq
  by_cases all : ∀ v ∈ S, P v
  · exact Walk.relax (P:=fun t => t ∈ S) (hb.2.1 _ hx _ hy) all
  push Not at all
  obtain ⟨v,hv,hd⟩ := all
  have hxv := fun he : x = v => hd (he ▸ hp)
  have hyv := fun he : y = v => hd (he ▸ hq)
  have k := hb.2.2 v hv _ (mem_erase.mpr ⟨hxv,hx⟩) _ (mem_erase.mpr ⟨hyv,hy⟩)
  exact Walk.relax (P:=fun t => t ∈ S.erase v) k (fun _ ht => h.keep hd (mem_erase.mp ht).1)

lemma edge_together (e : Edge g x y) : Together g x y :=
  fun _ _ hx hy => .single ⟨hx,hy,.inl e⟩

lemma pull_walk {P Q : V → Prop} (t : Walk h P x y)
    (f : ∀ a b, Edge h a b → P a → P b → Walk g Q a b) : Walk g Q x y := by
  induction t with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨hp,hq,h | h⟩ := e
    · exact Walk.join ih (f _ _ h hp hq)
    exact Walk.join ih (f _ _ h hq hp).flip

variable [Fintype V]

lemma level_charge (g : DAG V) (S : Finset V)
    (hs : ∀ x ∈ S, Hybrid g x) (ht : ∀ x ∈ S, ∀ y ∈ S, Together g x y) :
    S.card ≤ Level g := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have two : ∃ y, x ≠ y ∧ Together g x y ∧ ∀ z ∈ S, Together g z y := by
      by_cases hh : ∃ y ∈ S, x ≠ y
      · obtain ⟨y,hy,ne⟩ := hh
        exact ⟨y,ne,ht _ hx _ hy,fun _ hz => ht _ hz _ hy⟩
      obtain ⟨a,b,e,_,_⟩ := hybrid_edge_iff.mp (hs _ hx)
      refine ⟨a,(edge_ne e).symm,(edge_together e).flip,?_⟩
      intro z hz
      have hz' : x = z := by_contra fun he => hh ⟨z,hz,he⟩
      exact hz' ▸ (edge_together e).flip
    obtain ⟨y,ne,h,hall⟩ := two
    apply le_trans _ (level_by_block (common_block g x y ne h))
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_around.mpr ⟨ht _ hv _ hx,hall v hv⟩,hs v hv⟩
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  exact Nat.zero_le _

lemma charge_map {U : Type*} [DecidableEq U] [Fintype U] {k : DAG U}
    (f : U → V) (hf : Function.Injective f) (hh : ∀ x, Hybrid k x → Hybrid g (f x))
    (hp : ∀ x y, Hybrid k x → Hybrid k y → Together k x y → Together g (f x) (f y)) :
    Slimmer k g := by
  constructor
  · apply card_le_card_of_injOn f
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,hh x (mem_filter.mp hx).2⟩
    exact hf.injOn
  apply Finset.sup_le
  intro t ht
  rw [← card_image_of_injective _ hf]
  apply level_charge
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hh _ (mem_filter.mp hu).2
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨su,ku⟩ := mem_filter.mp hu
  obtain ⟨sv,kv⟩ := mem_filter.mp hv
  exact hp _ _ ku kv (block_peer (mem_filter.mp ht).2 su sv)

lemma charge (hh : ∀ x, Hybrid h x → Hybrid g x)
    (hp : ∀ x y, Hybrid h x → Hybrid h y → Together h x y → Together g x y) :
    Slimmer h g :=
  charge_map id Function.injective_id hh hp

lemma subgraph_slim (le : ∀ x y, Edge h x y → Edge g x y) : Slimmer h g := by
  refine charge ?_ ?_
  · intro x hx
    obtain ⟨u,v,e,f,ne⟩ := hybrid_edge_iff.mp hx
    exact hybrid_edge_iff.mpr ⟨u,v,le _ _ e,le _ _ f,ne⟩
  intro x y _ _ p P h hp hq
  exact pull_walk (p _ h hp hq) (fun _ _ e ha hb => .single ⟨ha,hb,.inl (le _ _ e)⟩)

end Proof

end AnchoredHybridsDraft
