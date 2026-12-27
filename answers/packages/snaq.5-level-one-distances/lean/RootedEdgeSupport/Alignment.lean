module

public import RootedEdgeSupport.Relabel

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A]

lemma directed_triangle (G H Z : Graph A) :
    (G \ Z).card ≤ (G \ H).card + (H \ Z).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro t ht
  obtain ⟨g,z⟩ := mem_sdiff.mp ht
  by_cases h : t ∈ H
  · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h,z⟩))
  · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨g,h⟩))

lemma cost_metric : IsNatMetric (residual (A := A)) := by
  unfold IsNatMetric residual
  refine ⟨?_,fun _ _ => max_comm _ _,?_⟩
  · intro G H
    constructor
    · intro h
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)))
    · rintro rfl
      simp
  · intro G H Z
    have := directed_triangle G H Z
    have := directed_triangle Z H G
    omega

lemma isometry (p : Renaming) (G H : Graph A) :
    residual (names p G) (names p H) = residual G H := by
  simp only [names,residual,← image_sdiff _ _ (token_inj p),
    card_image_of_injective _ (token_inj p)]

lemma some_action (G H : Graph A) :
    ∃ p, residual (names p G) H = alignment G H :=
  Nat.sInf_mem (s := {n : ℕ | ∃ p, residual (names p G) H = n})
    ⟨_,Equiv.refl ℕ,rfl⟩

lemma upper (G H : Graph A) (p : Renaming) :
    alignment G H ≤ residual (names p G) H :=
  Nat.sInf_le (s := {n : ℕ | ∃ p, residual (names p G) H = n}) ⟨p,rfl⟩

lemma invert (G H : Graph A) (p : Renaming) :
    residual (names p G) H = residual G (names p.symm H) := by
  rw [← isometry p.symm (names p G) H,names_trans,Equiv.self_trans_symm,names_refl]

theorem align_once {A : Type u} [DecidableEq A] (G H : Graph A) :
    distance (topology G) (topology H) = alignment G H ∧
    ∃ p, residual (names p G) H = distance (topology G) (topology H) := by
  obtain ⟨p,opt⟩ := some_action G H
  suffices h : distance (topology G) (topology H) = alignment G H from ⟨h,p,opt.trans h.symm⟩
  let weights := {n : ℕ | ∃ U ∈ orbit G, ∃ V ∈ orbit H, residual U V = n}
  have ne : weights.Nonempty := ⟨_,G,self_mem _,H,self_mem _,rfl⟩
  change sInf weights = alignment G H
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · exact ⟨_,⟨p,rfl⟩,H,self_mem _,opt⟩
  · obtain ⟨U,⟨p,rfl⟩,V,⟨q,rfl⟩,e⟩ := Nat.sInf_mem ne
    rw [← e, ← isometry q.symm (names p G) (names q H),names_trans,names_trans,
      Equiv.self_trans_symm,names_refl]
    exact upper _ _ _

lemma aligned_triangle (G H Z : Graph A) :
    alignment G Z ≤ alignment G H + alignment H Z := by
  obtain ⟨p,hp⟩ := some_action G H
  obtain ⟨q,hq⟩ := some_action H Z
  apply le_trans (upper _ _ (p.trans q))
  rw [← names_trans,← hp,← hq,← isometry q (names p G) H]
  exact cost_metric.2.2 _ _ _

lemma opposite (G H : Graph A) : alignment H G ≤ alignment G H := by
  obtain ⟨p,hp⟩ := some_action G H
  rw [← hp,invert,cost_metric.2.1]
  exact upper _ _ _

theorem topology_metric {A : Type u} [DecidableEq A] :
    IsNatMetric (distance (A := A)) := by
  have d (G H : Graph A) := (align_once G H).1
  refine ⟨?_,?_,?_⟩
  · intro X Y
    obtain ⟨G,rfl⟩ := present X
    obtain ⟨H,rfl⟩ := present Y
    rw [d,topology_criterion]
    constructor
    · intro h
      obtain ⟨p,hp⟩ := some_action G H
      exact ⟨p,(cost_metric.1 _ _).mp (hp.trans h)⟩
    · rintro ⟨p,rfl⟩
      exact Nat.eq_zero_of_le_zero ((upper _ _ p).trans ((cost_metric.1 _ _).mpr rfl).le)
  · intro X Y
    obtain ⟨G,rfl⟩ := present X
    obtain ⟨H,rfl⟩ := present Y
    rw [d,d]
    exact le_antisymm (opposite _ _) (opposite _ _)
  · intro X Y Z
    obtain ⟨G,rfl⟩ := present X
    obtain ⟨H,rfl⟩ := present Y
    obtain ⟨W,rfl⟩ := present Z
    rw [d,d,d]
    exact aligned_triangle G H W

theorem alignment_formula {A : Type u} [DecidableEq A] (G H : Graph A) :
    ∃ p : Renaming, (∀ q : Renaming,
      (names q G ∩ H).card ≤ (names p G ∩ H).card) ∧
        distance (topology G) (topology H) + (names p G ∩ H).card = max G.card H.card := by
  have eq (p : Renaming) :
      residual (names p G) H + (names p G ∩ H).card = max G.card H.card := by
    have u := card_sdiff_add_card_inter (names p G) H
    have v := card_sdiff_add_card_inter H (names p G)
    rw [inter_comm] at v
    have fixed : (names p G).card = G.card := card_image_of_injective _ (token_inj p)
    unfold residual
    omega
  obtain ⟨p,opt⟩ := (align_once G H).2
  refine ⟨p,?_,by rw [← opt];exact eq p⟩
  intro q
  have hi := upper G H q
  rw [← (align_once G H).1,← opt] at hi
  have := eq p
  have := eq q
  omega

end Net

end RootedEdgeSupport
