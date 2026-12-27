module

public import ReticulateTargets.Display

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M : Network} {S : List Pair} {σ : Perm}

lemma ren_effective (h : N.Binary) (hf : ∀ x ∈ N.leaves, σ x = x) (S : List Pair) :
    Effective (N.ren σ) S ↔ Effective N S := by
  induction S generalizing N with
  | nil => simp [Effective]
  | cons p S ih =>
    rw [Effective, Effective, ← ren_pick_fixed h hf, ih (h.pick p)
      (fun x hx => hf _ (h.pick_subset p hx))]
    exact and_congr_left' (not_congr ⟨fun e => by simpa using congrArg (ren · σ.symm) e,
      fun e => congrArg (ren · σ) e⟩)

lemma iso_minimal (hi : IsoOnLeaves N M) (h : N.Binary) (S : List Pair) :
    MinimalReduction M S ↔ MinimalReduction N S := by
  have hl := iso_leaves hi
  obtain ⟨σ,rfl,hf⟩ := iso_rep hi
  rw [MinimalReduction, MinimalReduction, hl, ren_effective h hf, ← ren_reduce_fixed h hf,
      ren_arcs_empty]

lemma TreeChild.ren (h : N.TreeChild) (σ : Perm) : (N.ren σ).TreeChild := by
  refine ⟨h.1.ren σ,?_⟩
  intro x hx ho
  obtain ⟨u,rfl⟩ := σ.surjective x
  rw [ren_out] at ho
  obtain ⟨v,hv,e⟩ := h.2 u ((ren_node σ).mp hx) ho
  exact ⟨σ v,by simp [mem_children.mp hv],by rw [ren_in,e]⟩

lemma iso_tc (hi : IsoOnLeaves N M) : M.TreeChild ↔ N.TreeChild := by
  obtain ⟨σ,rfl,_⟩ := iso_rep hi
  exact ⟨fun h => by simpa using h.ren σ.symm, fun h => h.ren σ⟩

lemma words_iff {X : Finset ℕ} {k : ℕ} :
    S ∈ words X k ↔ S.length ≤ k ∧ ∀ p ∈ S, p.1 ∈ X ∧ p.2 ∈ X := by
  induction k generalizing S with
  | zero => simp [words]; grind
  | succ k ih =>
    cases S with
    | nil => simp [words]
    | cons p S =>
      simp [words,ih]
      constructor
      · rintro ⟨a,ha,b,hb,⟨hl,hs⟩,rfl⟩; exact ⟨hl,⟨ha,hb⟩,hs⟩
      rintro ⟨hl,⟨ha,hb⟩,hs⟩
      exact ⟨_,ha,_,hb,⟨hl,hs⟩,rfl⟩

lemma mem_candidates {tc : Bool} : S ∈ N.candidates tc ↔ N.SequenceOK tc S := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine words_iff.mpr ⟨?_,fun p hp => (h.1.1.1 p hp).2⟩
  have := effective_len h.1.2.1
  omega

lemma Family.invariant (q : Family) (h : N.Binary) (hi : IsoOnLeaves N M) :
    q.accept M ↔ q.accept N := by
  cases q with
  | all => rfl
  | orchard => exact exists_congr (iso_minimal hi h)
  | treeChild => exact iso_tc hi

def Answers (N : Network) (q : Family) (F : Finset (List Pair)) (surv : Bool) :=
  ∀ T ∈ N.queries q, ∃ S ∈ F, Reduced N T S surv

lemma covers_all (N : Network) (F : Finset (List Pair)) (surv tc : Bool) :
    N.Covers .all F surv tc ↔ Cover N F surv tc :=
  ⟨fun h => ⟨h.1,fun T ht => h.2 T ht trivial⟩,fun h => ⟨h.1,fun T ht _ => h.2 T ht⟩⟩

lemma covers_iff (hb : N.Binary) (q : Family) (F : Finset (List Pair)) (surv tc : Bool) :
    N.Covers q F surv tc ↔ F ⊆ N.candidates tc ∧ N.Answers q F surv := by
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨fun S hs => mem_candidates.mpr (ok S hs),?_⟩
    intro T ht
    obtain ⟨hm,hq⟩ := mem_filter.mp ht
    exact all _ (((mem_outputs hb).mp hm).sub hb) hq
  rintro ⟨ok,all⟩
  refine ⟨fun _ hs => mem_candidates.mp (ok hs),?_⟩
  intro T ht hq
  obtain ⟨P,hp,hi⟩ := (sub_iff hb).mp ht
  have hq' := (q.invariant (hp.binary hb) hi).mp hq
  obtain ⟨S,hs,hr⟩ := all P (mem_filter.mpr ⟨(mem_outputs hb).mpr hp,hq'⟩)
  exact ⟨S,hs,(iso_reduced hi (hp.binary hb) N S surv).mpr hr⟩

end
end Network
end ReticulateTargets
