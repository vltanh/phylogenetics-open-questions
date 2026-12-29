module

public import CoupledClusters.Normalize
public import CoupledClusters.Anchors

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V} {x : ℕ}

lemma outgoing_sum (n : net N X) : N.arcs.card = ∑ u ∈ N.vertices, (post N.arcs u).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := N.vertices)
    (fun _ he => (arc_vertices n he).1)]
  apply sum_congr rfl
  intro u _
  unfold post
  symm
  apply card_image_of_injOn
  intro a ha b hb eq
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq

lemma swept_size (n : net N X) (s : switching N A) (hx : X.Nonempty) :
    let T := swept N A X
    ((T.vertices \ tips X).erase T.root).card = X.card - 2 := by
  let T := swept N A X
  let I := T.vertices \ tips X
  have h : net T X := swept_net n s hx
  have incoming : T.arcs.card = T.vertices.card - 1 := by
    rw [arc_sum (N := T) h.1, ← sum_erase_add _ _ (root_mem h), root_pre_zero h, add_zero]
    calc
      _ = ∑ _u ∈ T.vertices.erase T.root, 1 := by
        apply sum_congr rfl
        intro a ha
        exact (swept_pre n s (mem_erase.mp ha).2).trans (ite_eq_right (mem_erase.mp ha).1)
      _ = _ := by simp [card_erase_of_mem (root_mem h)]
  have outgoing : T.arcs.card = I.card * 2 := by
    rw [outgoing_sum h, ← sum_subset (show I ⊆ T.vertices from sdiff_subset) ?_]
    · calc
        _ = ∑ _u ∈ I, 2 := by
          apply sum_congr rfl
          intro a ha
          exact swept_post_eq n s (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
        _ = _ := by simp
    intro a ha hi
    exact swept_post_tip n s (by_contra fun nt => hi (mem_sdiff.mpr ⟨ha,nt⟩))
  have parts : I.card + X.card = T.vertices.card := by
    have eq := card_sdiff_add_card_eq_card h.2.1
    have size : (tips X).card = X.card := card_image_of_injective _ Sum.inl_injective
    rwa [size] at eq
  have pos : 0 < X.card := card_pos.mpr hx
  change (I.erase T.root).card = X.card - 2
  by_cases one : X.card = 1
  · have := card_le_card (erase_subset T.root I)
    omega
  have rt : T.root ∈ I := by
    refine mem_sdiff.mpr ⟨root_mem h,fun ht => ?_⟩
    obtain ⟨x,_,he⟩ := tip_form ht
    have e : labelOf X = labelOf {x} := he.trans (label_singleton _).symm
    exact one (card_eq_one.mpr ⟨x,label_eq.mp e⟩)
  rw [card_erase_of_mem rt]
  omega

lemma swept_label (n : net N X) (s : switching N A) (hu : u ∈ (swept N A X).vertices) :
    labelOf (desc (swept N A X).arcs X u) = u := by
  obtain ⟨v,_,rfl⟩ := swept_vertex.mp hu
  rw [swept_desc n s]
  rfl

/-- `thm:capacity` Every switching has exactly the binary number of proper clades. -/
theorem Proof.clade_card {N : Graph} {X : Finset ℕ} {A : Finset Arc}
    (n : net N X) (s : switching N A) : (clades N A X).card = X.card - 2 := by
  rcases X.eq_empty_or_nonempty with e | hx
  · have c : clades N A X = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro C h
      obtain ⟨h,lt,_⟩ := mem_filter.mp h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      have le := card_le_card (sub_desc A X v)
      have zero := card_eq_zero.mpr e
      omega
    rw [c,e]; simp
  let T := swept N A X
  have norm := Proof.normal_switching n s hx
  have sel : switching T T.arcs := by
    refine ⟨Subset.rfl,fun u hu hr => ?_⟩
    exact (swept_pre n s hu).trans (ite_eq_right hr)
  rw [← norm.2, ← swept_size n s hx]
  symm
  apply card_bij (fun u _ => desc T.arcs X u)
  · intro u hu
    obtain ⟨r,h'⟩ := mem_erase.mp hu
    obtain ⟨hv,nt⟩ := mem_sdiff.mp h'
    refine mem_filter.mpr ⟨mem_image_of_mem _ hv,?_,?_⟩
    · have pos := card_pos.mpr (swept_nonempty n s hv)
      by_contra! lt
      have c : (desc T.arcs X u).card = 1 := Nat.le_antisymm (Nat.le_of_lt_succ lt) pos
      obtain ⟨x,hx⟩ := card_eq_one.mp c
      have tip : x ∈ X := sub_desc T.arcs X u (by rw [hx]; simp)
      have e : Sum.inl x = u := (label_singleton x).symm.trans
        ((congrArg labelOf hx.symm).trans (swept_label n s hv))
      exact nt (e ▸ mem_tips.mpr tip)
    · exact fun he => r ((swept_label n s hv).symm.trans (congrArg labelOf he))
  · intro a ha b hb e
    have ea := swept_label n s (mem_sdiff.mp (mem_erase.mp ha).2).1
    have eb := swept_label n s (mem_sdiff.mp (mem_erase.mp hb).2).1
    exact ea.symm.trans ((congrArg labelOf e).trans eb)
  · intro C h
    obtain ⟨h,lt,ne⟩ := mem_filter.mp h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    refine ⟨v,mem_erase.mpr ⟨fun e => ne (e.symm ▸ swept_root_desc n s),
      mem_sdiff.mpr ⟨hv,?_⟩⟩,rfl⟩
    intro ht
    obtain ⟨x,hh,rfl⟩ := tip_form ht
    rw [on_tip norm.1.2.1 sel hh,card_singleton] at lt
    omega

/-- `thm:cap` Feasibility bounds fully resolved inputs without a clade hypothesis. -/
theorem Proof.anchor_cap {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    (anchors P).card ≤ 2^k := by
  have _ := hp.1
  exact Proof.anchor_cap_of h (fun _ n _ s => (Proof.clade_card n s).le)

/-- `thm:share` Near saturation leaves at most one common residual switching. -/
theorem Proof.residual_common_switching {P : Profile} {k : ℕ} (h : Feasible P k)
    (near : 2 ^ k - 1 ≤ (anchors P).card) :
    ∃ (N : Graph) (T : Row), net N P.taxa ∧ rank N ≤ k ∧
      (∀ t ∈ P.rows, Displays N P.taxa t) ∧
      (∀ t ∈ P.rows, (∀ u ∈ anchors P, ¬ t ⊆ u) → t ⊆ T) ∧
      (T = ∅ ∨ T ∈ switchedFamilies N P.taxa) := by
  exact Proof.residual_common_switching_of h near (fun _ n _ s => (Proof.clade_card n s).le)

end
end CoupledClustersChallenge
