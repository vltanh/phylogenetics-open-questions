module

public import TemporalRefinement.Anchors

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {A B : Finset ℕ} {a b c i l : ℕ} {E F T : Links} {e g : Link} {S : Row} {f : ℕ → ℕ}

variable {G : Graph} {p : ℕ → V} {v w : V} {J : Finset Arc}


theorem Base.output_sum (h : Base G) : (∑ v ∈ G.vertices, (post G.arcs v).card) =
    G.arcs.card := by
  have hm : Set.MapsTo Prod.fst (G.arcs : Set Arc) (G.vertices : Set V) := fun a he => (h.edges a he).1
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro v _
  exact card_image_of_injOn (fun a ha b hb he => Prod.ext
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)

theorem Fits.internal_count (h : Fits m G P.taxa Sum.inl) :
    (internalNodes G).card ≤ P.taxa.card + 2*rank G := by
  let I := internalNodes G
  have he : G.vertices \ (P.taxa.image (Sum.inl : ℕ → V)) = I := by
    ext v
    unfold I internalNodes
    rw [mem_sdiff,mem_filter]
    apply and_congr_right
    intro hv
    rw [h.tip v hv,← ne_empty_iff_nonempty]
  have hsub : P.taxa.image (Sum.inl : ℕ → V) ⊆ G.vertices := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact h.point _ hx
  have hle := card_sdiff_add_card_eq_card hsub
  rw [he,card_image_of_injective _ Sum.inl_injective] at hle
  have hi : I ⊆ G.vertices := filter_subset _ _
  have hn : ∑ _v ∈ I, 2 ≤ ∑ v ∈ I,
      ((post G.arcs v).card + ((pre G.arcs v).card - 1)) := by
    apply sum_le_sum
    intro v hv
    obtain ⟨hv',ho⟩ := mem_filter.mp hv
    rcases le_or_gt (pre G.arcs v).card 1 with hh | hh
    · rw [h.low v hv' hh ho]
      omega
    have := card_pos.mpr ho
    omega
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hn
  have htop := hn.trans (Nat.add_le_add (sum_le_sum_of_subset hi) (sum_le_sum_of_subset hi))
  rw [h.toBase.output_sum,← h.toBase.rank_sum] at htop
  change I.card ≤ _
  unfold rank at *
  omega

theorem Base.input_bound (h : Base G) (F : Finset V) (hf : F ⊆ G.vertices) :
    (F.biUnion (pre G.arcs)).card ≤ F.card + rank G := by
  have hl : (∑ v ∈ F, (pre G.arcs v).card) ≤
      ∑ v ∈ F, (1 + ((pre G.arcs v).card - 1)) := sum_le_sum (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hl
  rw [h.rank_sum]
  exact card_biUnion_le.trans (hl.trans (Nat.add_le_add_left (sum_le_sum_of_subset hf) _))

namespace Supports

variable (h : Supports m P G p)
include h


theorem missing : (P.taxa \ ordinary P G p).card ≤ rank G := by
  let F := (P.taxa \ ordinary P G p).image p
  have hc : F.card = (P.taxa \ ordinary P G p).card :=
    card_image_of_injOn (h.distinct.mono sdiff_subset)
  have hf : F ⊆ G.vertices := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (h.anchor (mem_sdiff.mp ha).1)).1
  rw [← hc,h.shape.toBase.rank_sum]
  have hle : ∑ _v ∈ F, 1 ≤ ∑ v ∈ F, ((pre G.arcs v).card - 1) := by
    apply sum_le_sum
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ha',hn⟩ := mem_sdiff.mp ha
    have hh : ¬ (pre G.arcs (p a)).card ≤ 1 := fun he => hn (mem_filter.mpr ⟨ha',he⟩)
    omega
  rw [sum_const,smul_eq_mul,mul_one] at hle
  exact hle.trans (sum_le_sum_of_subset hf)

theorem crowded (hx : x ∈ ordinary P G p) (hn : x ∈ sinks P (naturalLinks P G p)) :
    ∃ w ∈ internalNodes G \ (ordinary P G p).image p, (p x,w) ∈ G.arcs := by
  obtain ⟨hxx,hlo⟩ := mem_filter.mp hx
  obtain ⟨hi,ho⟩ := mem_filter.mp (h.anchor hxx)
  have hc := h.shape.low _ hi hlo ho
  have hxt := outgoing.mpr (h.pendant hxx)
  have hpos : 0 < ((post G.arcs (p x)).erase (.inl x)).card := by
    rw [card_erase_of_mem hxt,hc]
    decide
  obtain ⟨w,hw⟩ := card_pos.mp hpos
  obtain ⟨hne,hw'⟩ := mem_erase.mp hw
  have he := outgoing.mp hw'
  have hwv := (h.shape.ends he).2
  refine ⟨w,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwv,?_⟩,?_⟩,he⟩
  · by_contra hz
    obtain ⟨y,hy,hy'⟩ := mem_image.mp ((h.shape.tip _ hwv).mpr
      (not_nonempty_iff_eq_empty.mp hz))
    subst w
    have hh := incoming.mpr he
    rw [h.parent y hy,mem_singleton] at hh
    exact hne (congrArg Sum.inl (h.distinct hxx hy hh).symm)
  intro hz
  obtain ⟨y,hy,hyp⟩ := mem_image.mp hz
  subst w
  exact (mem_sdiff.mp hn).2 (mem_image.mpr ⟨(x,y),natural_mem.mpr ⟨⟨hx,hy⟩,he⟩,rfl⟩)

theorem shortfall : (sinks P (naturalLinks P G p)).card ≤ 5*rank G := by
  let Y := ordinary P G p
  let Z := sinks P (naturalLinks P G p)
  let F := internalNodes G \ Y.image p
  have hy : Y ⊆ P.taxa := filter_subset _ _
  have hcount : P.taxa.card ≤ Y.card + rank G := by
    have hs := card_sdiff_add_card_eq_card hy
    have hle : (P.taxa \ Y).card ≤ rank G := h.missing
    omega
  have hf : F ⊆ G.vertices := sdiff_subset.trans (filter_subset _ _)
  have hz : F.card ≤ 3*rank G := by
    have hi : Y.image p ⊆ internalNodes G := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact h.anchor (hy hx)
    have hs := card_sdiff_add_card_eq_card hi
    rw [card_image_of_injOn (h.distinct.mono hy)] at hs
    have hh := h.shape.internal_count
    unfold F
    omega
  have hp : (Z ∩ Y).card ≤ (F.biUnion (pre G.arcs)).card := by
    apply card_le_card_of_injOn p
    · intro x hx
      obtain ⟨w,hw,he⟩ := h.crowded (mem_inter.mp hx).2 (mem_inter.mp hx).1
      exact mem_biUnion.mpr ⟨w,hw,incoming.mpr he⟩
    exact h.distinct.mono (inter_subset_right.trans hy)
  have hle : (Z \ Y).card ≤ rank G := by
    refine (card_le_card ?_).trans h.missing
    exact fun _ ha => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp ha).1).1,(mem_sdiff.mp ha).2⟩
  have := hp.trans (h.shape.toBase.input_bound F hf)
  have := card_sdiff_add_card_inter Z Y
  change Z.card ≤ _
  omega

end Supports

end TemporalRefinement
