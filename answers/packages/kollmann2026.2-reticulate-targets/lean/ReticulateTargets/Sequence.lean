module

public import ReticulateTargets.Rename

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M : Network} {x y z : ℕ} {p : Pair} {S T : List Pair} {σ : Perm}

lemma iso_rep (h : IsoOnLeaves N M) :
    ∃ ρ : Perm, N.ren ρ = M ∧ ∀ x ∈ N.leaves, ρ x = x := by
  obtain ⟨f,hr,hi,hfix,_,ha⟩ := h
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair (fun x : N.nodes => x.val)
    (fun x : N.nodes => f x.val) Subtype.val_injective
    (fun a b e => Subtype.ext (hi _ a.property _ b.property e))
  refine ⟨ρ,ext ((hρ ⟨_,root_mem N⟩).trans hr) ?_,
    fun x hx => (hρ ⟨_,(mem_leaf.mp hx).1⟩).trans (hfix x hx)⟩
  refine Eq.trans (Finset.image_congr ?_) ha
  rintro ⟨x,y⟩ e
  exact Prod.ext (hρ ⟨_,E.left (N := N) e⟩) (hρ ⟨_,E.right (N := N) e⟩)

lemma iso_ren (h : ∀ x ∈ N.leaves, σ x = x) : IsoOnLeaves N (N.ren σ) :=
  ⟨σ,rfl,fun _ _ _ _ e => σ.injective e,h,(ren_nodes σ N).symm,rfl⟩

lemma iso_refl (N : Network) : IsoOnLeaves N N :=
  ⟨id,rfl,fun _ _ _ _ e => e,fun _ _ => rfl,by simp,by simp⟩

lemma iso_leaves (h : IsoOnLeaves N M) : M.leaves = N.leaves := by
  obtain ⟨ρ,rfl,hf⟩ := iso_rep h
  rw [ren_leaves]
  exact (Finset.image_congr (g := id) hf).trans image_id

lemma ren_arcs_empty : (N.ren σ).arcs = ∅ ↔ N.arcs = ∅ := by simp [ren]

@[simp] lemma reduce_nil : N.reduce [] = N := rfl

@[simp] lemma reduce_cons : N.reduce (p :: S) = (N.pick p).reduce S := rfl

lemma reduce_append : N.reduce (S ++ T) = (N.reduce S).reduce T := by simp [reduce]

lemma Binary.reduce (h : N.Binary) (S : List Pair) : (N.reduce S).Binary := by
  induction S generalizing N with
  | nil => exact h
  | cons p S ih => exact ih (h.pick p)

lemma Binary.reduce_subset (h : N.Binary) (S : List Pair) :
    (N.reduce S).leaves ⊆ N.leaves := by
  induction S generalizing N with
  | nil => exact Subset.rfl
  | cons p S ih => exact (ih (h.pick p)).trans (h.pick_subset p)

lemma pick_noop (h : p.1 ∉ N.leaves ∨ p.2 ∉ N.leaves ∨ p.1 = p.2) : N.pick p = N := by
  rcases N.pick_cases p with e|⟨_,hp⟩
  · exact e
  exact (h.elim (· hp.first) (fun k => k.elim (· hp.second) hp.ne)).elim

lemma ren_pick_fixed (h : N.Binary) (hf : ∀ x ∈ N.leaves, σ x = x) (p : Pair) :
    (N.pick p).ren σ = (N.ren σ).pick p := by
  by_cases e : p.1 ∈ N.leaves ∧ p.2 ∈ N.leaves
  · rw [ren_pick σ h, show act σ p = p from Prod.ext (hf _ e.1) (hf _ e.2)]
  have he : (N.ren σ).leaves = N.leaves := iso_leaves (iso_ren hf)
  rw [pick_noop (N := N) (p := p) (by tauto),
      pick_noop (N := N.ren σ) (p := p) (by rw [he]; tauto)]

lemma ren_reduce_fixed (h : N.Binary) (hf : ∀ x ∈ N.leaves, σ x = x) (S : List Pair) :
    (N.reduce S).ren σ = (N.ren σ).reduce S := by
  induction S generalizing N with
  | nil => rfl
  | cons p S ih =>
    rw [reduce_cons, reduce_cons, ← ren_pick_fixed h hf]
    exact ih (h.pick p) (fun x hx => hf _ (h.pick_subset p hx))

lemma empty_leaves (he : N.arcs = ∅) : N.leaves = {N.root} := by
  simp [leaves,nodes,he,outdeg_zero,E,arcRel]

lemma empty_root (he : N.arcs = ∅) (hl : x ∈ N.leaves) : N.root = x := by
  rw [empty_leaves he,mem_singleton] at hl
  exact hl.symm

lemma iso_reduced (h : IsoOnLeaves N M) (hb : N.Binary) (P : Network)
    (S : List Pair) (survival : Bool) :
    Reduced P M S survival ↔ Reduced P N S survival := by
  obtain ⟨ρ,rfl,hf⟩ := iso_rep h
  rw [Reduced,Reduced,← ren_reduce_fixed hb hf,ren_arcs_empty,ren_root]
  constructor
  · rintro ⟨he,hw⟩
    have hr := hf _ (hb.reduce_subset S (show (N.reduce S).root ∈ (N.reduce S).leaves
      by rw [empty_leaves he]; simp))
    exact ⟨he,fun e => (hw e).trans hr⟩
  rintro ⟨he,hw⟩
  have hr := hf _ (hb.reduce_subset S (show (N.reduce S).root ∈ (N.reduce S).leaves
    by rw [empty_leaves he]; simp))
  exact ⟨he,fun e => (hw e).trans hr.symm⟩

lemma effective_len (h : Effective N S) : S.length + (N.reduce S).arcs.card ≤ N.arcs.card := by
  induction S generalizing N with
  | nil => simp
  | cons p S ih =>
    rw [Effective] at h
    rw [List.length_cons,reduce_cons]
    have := ih h.2
    have := pick_lt h.1
    omega

lemma finish_or_removed (h : N.Binary) (he : (N.reduce S).arcs = ∅)
    (hx : x ∈ N.leaves) : (N.reduce S).root = x ∨ ∃ q ∈ S, q.1 = x := by
  induction S generalizing N with
  | nil => exact .inl (empty_root he hx)
  | cons p S ih =>
    by_cases e : p.1 = x
    · exact .inr ⟨p,List.mem_cons_self,e⟩
    rw [reduce_cons]
    rcases ih (h.pick p) he (h.pick_keep hx (Ne.symm e)) with eq|⟨q,hq,e⟩
    · exact .inl eq
    exact .inr ⟨q,List.mem_cons_of_mem _ hq,e⟩

lemma final_second (h : N.Binary) (eff : Effective N (p :: S))
    (he : (N.reduce (p :: S)).arcs = ∅) :
    ((p :: S).getLast?.map Prod.snd) = some (N.reduce (p :: S)).root := by
  induction S generalizing N p with
  | nil =>
    rw [Effective] at eff
    obtain ⟨_,hp⟩ := (N.pick_cases p).resolve_left eff.1
    have h₁ := empty_root he (hp.keep h hp.second hp.ne.symm)
    exact congrArg some h₁.symm
  | cons q S ih =>
    rw [Effective] at eff
    exact ih (h.pick p) eff.2 he

lemma minimal_of_finish (h : N.Binary) (eff : Effective N S) (he : (N.reduce S).arcs = ∅) :
    MinimalReduction N S := by
  refine ⟨?_,eff,he⟩
  induction S generalizing N with
  | nil => simp [CPS,sequenceCondition]
  | cons p S ih =>
    rw [Effective] at eff
    obtain ⟨_,hp⟩ := (N.pick_cases p).resolve_left eff.1
    obtain ⟨hs,hc⟩ := ih (h.pick p) eff.2 he
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq'
      · exact ⟨hp.ne,hp.first,hp.second⟩
      obtain ⟨ne,fx,fy⟩ := hs q hq'
      exact ⟨ne,h.pick_subset p fx,h.pick_subset p fy⟩
    rw [sequenceCondition]
    refine ⟨?_,hc⟩
    rcases (finish_or_removed (S := S) (h.pick p) he (hp.keep h hp.second hp.ne.symm))
      with hw|hh
    · left
      cases S with
      | nil => rfl
      | cons q S => rw [final_second (h.pick p) eff.2 he,hw]; rfl
    exact .inr hh

end
end Network
end ReticulateTargets
