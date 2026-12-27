module

public import SignedParsimony.Components

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

variable {N : Network} {u v w h a b : ℕ} {S : Finset ℕ} {label x : Character}
    {A B : Lineage}

lemma base_singletons (bin : N.Binary) (hv : validLineage N S label A)
    (h : v ∈ rootComponent N) : (A v).card = 1 := by
  have p := base_path h
  clear h
  induction p with
  | refl => exact hv.1
  | @tail u v _ e ih =>
    have le := hv.2.2.2 v (mem_erase.mpr ⟨target_ne bin e.1,target_in e.1⟩)
    rw [tree_parent bin e,sum_singleton,ih] at le
    exact le_antisymm le (one_le_card.mpr (hv.2.1 _ (target_in e.1)).1)

lemma base_agreement (bin : N.Binary) (hv : validLineage N S label A) :
    ∃ x : Character, rootedLabeling N S label x ∧ agreement N x A := by
  have single (v) : ∃ s, v ∈ rootComponent N → A v = {s} := by
    by_cases h : v ∈ rootComponent N
    · obtain ⟨s,e⟩ := card_eq_one.mp (base_singletons bin hv h)
      exact ⟨s,fun _ => e⟩
    exact ⟨0,fun k => (h k).elim⟩
  choose x hx using single
  refine ⟨x,⟨?_,?_⟩,hx⟩
  · intro v h
    exact (hv.2.1 v (base_node h)).2 ((hx v h).symm ▸ mem_singleton_self _)
  intro v h hl
  exact singleton_inj.mp ((hx _ h).symm.trans (hv.2.2.1 _ hl))

lemma parent_agrees (s : SemiSimplex N) (ag : agreement N x A)
    (hh : h ∈ N.reticulations) :
    incoming N A h = {x (first N h),x (last N h)} ∧
      (∑ u ∈ N.parents h, (A u).card) = 2 := by
  obtain ⟨e,n⟩ := parent_pair hh
  have hf : first N h ∈ N.parents h := e.symm ▸ mem_insert_self ..
  have hl : last N h ∈ N.parents h := e.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have l := ag _ (mem_sdiff.mp (retic_parent s hh hf)).1
  have r := ag _ (mem_sdiff.mp (retic_parent s hh hl)).1
  rw [incoming,e]
  rw [biUnion_insert,singleton_biUnion,sum_insert (show first N h ∉ ({last N h} : Finset ℕ)
    from fun he => n (mem_singleton.mp he)),sum_singleton,l,r,singleton_union]
  simp

lemma inherited (s : SemiSimplex N) (hv : validLineage N S label A)
    (ag : agreement N x A) (hh : h ∈ N.reticulations) :
    pendantFeasible N S label h A := by
  refine ⟨?_,fun _ hx => hv.2.1 _ (mem_filter.mp hx).1,
    fun _ _ => hv.2.2.1 _,fun _ hz => hv.2.2.2 _ (mem_erase.mpr
      ⟨pendant_not_root s.1.1 hh (mem_erase.mp hz).2,(mem_filter.mp (mem_erase.mp hz).2).1⟩)⟩
  have hcap := hv.2.2.2 h (mem_erase.mpr ⟨retic_ne s.1.1 hh,(mem_filter.mp hh).1⟩)
  rwa [(parent_agrees s ag hh).2] at hcap

lemma assembled (s : SemiSimplex N) (hx : rootedLabeling N S label x)
    (ag : agreement N x A) (parts : ∀ h ∈ N.reticulations, pendantFeasible N S label h A) :
    validLineage N S label A := by
  have split (v) (hv : v ∈ N.nodes) :
      v ∈ rootComponent N ∨ ∃ h ∈ N.reticulations, v ∈ pendant N h := by
    obtain ⟨r,hr,p⟩ := exists_start s.1.1 hv
    rcases mem_insert.mp hr with he|hr
    · exact .inl (mem_filter.mpr ⟨hv,he ▸ p⟩)
    exact .inr ⟨_,hr,mem_filter.mpr ⟨hv,p⟩⟩
  refine ⟨by rw [ag _ (root_base N),card_singleton],?_,?_,?_⟩
  · intro v hv
    rcases split v hv with h|⟨k,hk,hm⟩
    · rw [ag _ h]
      exact ⟨singleton_nonempty _,singleton_subset_iff.mpr (hx.1 _ h)⟩
    exact (parts _ hk).2.1 _ hm
  · intro v hv
    rcases split v (mem_filter.mp hv).1 with h|⟨k,hk,hm⟩
    · rw [ag _ h,hx.2 _ h hv]
    exact (parts _ hk).2.2.1 _ hm hv
  intro v hv
  obtain ⟨n,hv⟩ := mem_erase.mp hv
  rcases split v hv with h|⟨k,hk,hm⟩
  · obtain ⟨u,p⟩ := singleton_parent s.1.1 hv n (base_not_retic s.1.1 h)
    have e := parent_iff.mp (show u ∈ N.parents v by rw [p]; exact mem_singleton_self _)
    rw [p,sum_singleton,ag _ h,ag _ (base_parent s.1.1 h e),card_singleton,card_singleton]
  by_cases he : v = k
  · subst v
    rw [(parent_agrees s ag hk).2]
    exact (parts _ hk).1
  exact (parts _ hk).2.2.2 _ (mem_erase.mpr ⟨he,hm⟩)

lemma same_pendant (bin : N.Binary) (hh : h ∈ N.reticulations)
    (he : ∀ v ∈ pendant N h, A v = B v) :
    (pendantFeasible N S label h A → pendantFeasible N S label h B) ∧
    pendantCost N h a b A = pendantCost N h a b B := by
  constructor
  · intro ha
    refine ⟨(he _ (pendant_head hh)) ▸ ha.1,?_,?_,?_⟩
    · intro v hv
      rw [← he v hv]
      exact ha.2.1 v hv
    · intro v hv
      rw [← he v hv]
      exact ha.2.2.1 v hv
    intro v hv
    obtain ⟨u,hu,p⟩ := pendant_parent bin hv
    have hc := ha.2.2.2 v hv
    rw [p,sum_singleton,he _ (mem_erase.mp hv).2,he _ hu] at hc
    rwa [p,sum_singleton]
  unfold pendantCost
  rw [he _ (pendant_head hh)]
  congr 1
  refine sum_congr rfl ?_
  intro v hv
  obtain ⟨u,hu,p⟩ := pendant_parent bin hv
  simp [charge,incoming,p,he _ (mem_erase.mp hv).2,he _ hu]

noncomputable def glue (N : Network) (x : Character) (D : ℕ → Lineage) : Lineage :=
  fun v => if home N v = N.root then {x v} else D (home N v) v

lemma glue_agrees (bin : N.Binary) (x : Character) (D : ℕ → Lineage) :
    agreement N x (glue N x D) := by
  intro v hv
  simp [glue,home_base bin hv]

lemma glue_pendant (bin : N.Binary) (hh : h ∈ N.reticulations) (x : Character)
    (D : ℕ → Lineage) (v) (hv : v ∈ pendant N h) : D h v = glue N x D v := by
  simp [glue,home_pendant bin hh hv,retic_ne bin hh]

end SignedParsimony
