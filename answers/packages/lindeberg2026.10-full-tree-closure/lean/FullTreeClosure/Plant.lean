module

public import FullTreeClosure.Mandatory

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

open Circuit
variable {N : Type*} [DecidableEq N] {D : Circuit N}
    {u v : N} {b : Bool} {p q : Label (Leaf N)}
    {A : Finset (Comparison (Leaf N))} {S : Finset N}

lemma seed_member : (p,q) ∈ seeds S ↔ ∃ v ∈ S, p = pair (some v) ∧ q = pair none := by
  constructor
  · intro h
    obtain ⟨v,hv,k⟩ := mem_image.mp h
    exact ⟨v,hv,(congrArg Prod.fst k).symm,(congrArg Prod.snd k).symm⟩
  rintro ⟨v,hv,rfl,rfl⟩
  exact mem_image.mpr ⟨v,hv,rfl⟩

lemma seeds_card (S : Finset N) : (seeds S).card = S.card := by
  unfold seeds
  apply card_image_of_injective
  intro a b h
  exact Option.some.inj (pair_inj (congrArg Prod.fst h))

variable [Fintype N]

lemma arcs_card (D : Circuit N) (S : Finset N) :
    (D.arcs S).card = 2 * Fintype.card N + S.card := by
  have dis : Disjoint D.mandatory (seeds S) := by
    rw [disjoint_left]
    rintro ⟨p,q⟩ g k
    obtain ⟨v,b,_,rfl⟩ := mandatory_member.mp g
    obtain ⟨w,_,_,e⟩ := seed_member.mp k
    exact Option.some_ne_none _ (pair_inj e)
  rw [arcs,card_union_of_disjoint dis,mandatory_card,seeds_card]

lemma seed_raw (D : Circuit N) (hv : v ∈ S) :
    Raw (D.arcs S) (pair (some v)) (pair none) :=
  mem_union_right _ (seed_member.mpr ⟨v,hv,rfl,rfl⟩)

lemma port_raw (D : Circuit N) (S : Finset N) (v : N) (b : Bool) :
    Raw (D.arcs S) (diagonal (some v,b)) (pair (some (D.pred v b))) :=
  mem_union_left _ (mandatory_member.mpr ⟨v,b,rfl,rfl⟩)

lemma faithful_arcs (D : Circuit N) (S : Finset N) : Faithful D.order (D.arcs S) := by
  apply strict_faithful (P:=circuitProfile D)
  intro p q g
  change D.order p q ∧ ¬ D.order q p
  rcases mem_union.mp g with m|s
  · obtain ⟨v,b,rfl,rfl⟩ := mandatory_member.mp m
    refine ⟨⟨.inl (card_singleton _),active_pair _,?_⟩,?_⟩
    · rw [mask_pair]
      exact singleton_subset_iff.mpr (layer_mem.mpr (.inr rfl))
    rintro ⟨_,_,h⟩
    rw [mask_leaf] at h
    have := card_le_card h
    rw [pair_card,card_singleton] at this
    omega
  obtain ⟨v,_,rfl,rfl⟩ := seed_member.mp s
  refine ⟨⟨active_pair _,active_pair _,?_⟩,?_⟩
  · rw [mask_pair,layer]
    exact subset_univ _
  rintro ⟨_,_,h⟩
  rw [mask_pair] at h
  exact layer_excludes D v false (h (pair_mem _ _))

lemma ports_supported (D : Circuit N) (S : Finset N) (v : N) :
    Supported (D.arcs S) (pair (some v)) := by
  obtain ⟨w,b,rfl⟩ := D.outgoing v
  exact (raw_support (port_raw D S w b)).2

lemma hits_activate (h : D.Hits S) (v : N) :
    Plus (D.arcs S) (pair (some v)) (pair none) := by
  by_contra hn
  let T : Set N := {u | ¬ Plus (D.arcs S) (pair (some u)) (pair none)}
  have t : ∀ u ∈ T, ∃ b, D.pred u b ∈ T := by
    intro u hu
    by_contra! fail
    apply hu
    apply plus_cross (ports_supported D S u)
    rintro ⟨j,b⟩ he
    obtain rfl : j = some u := pair_point he
    have g : Plus (D.arcs S) (pair (some (D.pred u b))) (pair none) :=
      by_contra (fail b)
    exact ⟨_,plus_step (plus_raw (port_raw D S u b)) g,mem_singleton_self _⟩
  obtain ⟨w,hw,g⟩ := h T ⟨v,hn⟩ t
  exact g (plus_raw (seed_raw D hw))

lemma source_support [Nonempty N] (h : D.Hits S) (hp : active p) :
    Supported (D.arcs S) p := by
  rcases active_cases hp with ⟨x,rfl⟩|⟨i,rfl⟩
  · exact diag_support _ _
  cases i with
  | none => exact (plus_support (hits_activate h (Classical.arbitrary N))).2
  | some v => exact ports_supported _ _ _

lemma arcs_masks [Nonempty N] (h : D.Hits S) : FullMasks (circuitProfile D) (D.arcs S) := by
  intro p hp x hx
  change x ∈ D.mask p at hx
  have seen (hy : x ∈ p.val) := seen_self (source_support h hp) hy
  rcases active_cases hp with ⟨y,rfl⟩|⟨i,rfl⟩
  · rw [mask_leaf] at hx
    exact seen hx
  rw [mask_pair] at hx
  obtain ⟨j,b⟩ := x
  cases i with
  | none =>
    cases j with
    | none => exact seen (pair_mem _ _)
    | some v => exact ⟨_,hits_activate h v,pair_mem _ b⟩
  | some u =>
    cases j with
    | none => exact (layer_excludes _ _ _ hx).elim
    | some v =>
      rcases layer_mem.mp hx with rfl|rfl
      · exact seen (pair_mem _ _)
      exact ⟨_,plus_raw (port_raw D S v b),mem_singleton_self _⟩

/-- `thm:circuit` Hitting the obstructions supplies a generator of the predicted size. -/
theorem encode_circuit [Nonempty N] (D : Circuit N) (S : Finset N) (h : D.Hits S) :
    Generates D.order (D.arcs S) ∧ (D.arcs S).card = 2 * Fintype.card N + S.card := by
  have f := faithful_arcs D S
  exact ⟨⟨f,(masks_iff (circuitProfile D) _ (fun _ _ g => (f _ _ g).1)).mpr
    ⟨fun _ => source_support h,arcs_masks h⟩⟩,arcs_card _ _⟩

end FullTreeClosureDraft.Proof
