module

public import CoupledClusters.Sweep

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V} {x : ℕ}

lemma decreases (n : net N X) (s : switching N A) (h : (u,v) ∈ (swept N A X).arcs) :
    desc (swept N A X).arcs X v ⊂ desc (swept N A X).arcs X u := by
  obtain ⟨_,_,_,_,lt,rfl,rfl⟩ := swept_arc.mp h
  rwa [swept_desc n s, swept_desc n s]

lemma swept_nonempty (n : net N X) (s : switching N A) (h : u ∈ (swept N A X).vertices) :
    (desc (swept N A X).arcs X u).Nonempty := by
  obtain ⟨v,hv,rfl⟩ := swept_vertex.mp h
  rw [swept_desc n s]
  exact (mem_filter.mp hv).2

lemma swept_root_desc (n : net N X) (s : switching N A) :
    desc (swept N A X).arcs X (swept N A X).root = X := by
  exact Subset.antisymm (sub_desc _ _ _) fun _ hx => mem_desc.mpr
    ⟨hx,swept_reach n s (swept_tip n s hx)⟩

lemma distinct_edge_origin (n : net N X) (s : switching N A) (h : (u,v) ∈ A)
    (hv : (desc A X v).Nonempty) (lt : desc A X v ⊂ desc A X u)
    (q : (w,z) ∈ A) (hz : (desc A X z).Nonempty) (l' : desc A X z ⊂ desc A X w)
    (e : project A X w = project A X u) : w = u := by
  have e' := project_eq.mp e
  exact path_antisymm n s (same_boundary n s h hv lt e') (same_boundary n s q hz l' e'.symm)

lemma distinct_edge_target (n : net N X) (s : switching N A) (h : (u,v) ∈ A)
    (hv : (desc A X v).Nonempty) (lt : desc A X v ⊂ desc A X u)
    (q : (w,z) ∈ A) (l' : desc A X z ⊂ desc A X w)
    (e : project A X z = project A X v) : z = v := by
  have e' := project_eq.mp e
  obtain ⟨x,hx⟩ := hv
  have hz : x ∈ desc A X z := e'.symm ▸ hx
  have r := (edge_cut n s h (mem_desc.mp hx).2 (mem_desc.mp hz).2).resolve_left
    (fun p => lt.2 (e' ▸ along p))
  have t := (edge_cut n s q (mem_desc.mp hz).2 (mem_desc.mp hx).2).resolve_left
    (fun p => l'.2 (e'.symm ▸ along p))
  exact path_antisymm n s t r

lemma swept_pre (n : net N X) (s : switching N A) (hu : u ∈ (swept N A X).vertices) :
    (pre (swept N A X).arcs u).card = if u = (swept N A X).root then 0 else 1 := by
  split
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have bad := (decreases n s (mem_pre.mp hw)).2
    rw [h,swept_root_desc n s] at bad
    exact bad (sub_desc _ _ _)
  next h =>
    apply Nat.le_antisymm
    · refine card_le_one_iff.mpr (fun {v w} hv hw => ?_)
      obtain ⟨a,b,he,hb,lt,rfl,hq⟩ := swept_arc.mp (mem_pre.mp hv)
      obtain ⟨c,d,hf,_,l',rfl,hp⟩ := swept_arc.mp (mem_pre.mp hw)
      have e := distinct_edge_target n s he hb lt hf l' (hp.trans hq.symm)
      exact congrArg (project A X) (prev_unique n s he (e ▸ hf))
    · rcases (swept_reach n s hu).cases_tail with e|⟨v,_,hv⟩
      · exact (h e).elim
      exact card_pos.mpr ⟨_,mem_pre.mpr hv⟩

lemma swept_post_le (n : net N X) (s : switching N A) (u : V) :
    (post (swept N A X).arcs u).card ≤ 2 := by
  rcases (post (swept N A X).arcs u).eq_empty_or_nonempty with e | ⟨v,hv⟩
  · simp [e]
  obtain ⟨a,b,he,hb,lt,rfl,_⟩ := swept_arc.mp (mem_post.mp hv)
  apply le_trans _ (out_le_two n (arc_vertices n (s.1 he)).1)
  apply card_le_card_of_surjOn (project A X)
  intro w hw
  obtain ⟨c,d,hf,hd,l',hp,hq⟩ := swept_arc.mp (mem_post.mp hw)
  have e := distinct_edge_origin n s he hb lt hf hd l' hp
  exact ⟨d,mem_post.mpr (e ▸ s.1 hf),hq⟩

lemma swept_post_eq (n : net N X) (s : switching N A) (hu : u ∈ (swept N A X).vertices)
    (nt : u ∉ tips X) : (post (swept N A X).arcs u).card = 2 := by
  let B := (swept N A X).arcs
  have child {x} (hx : x ∈ desc B X u) : ∃ v ∈ post B u, x ∈ desc B X v := by
    obtain ⟨h,p⟩ := mem_desc.mp hx
    rcases p.cases_head with e|⟨v,hv,hq⟩
    · exact (nt (e.symm ▸ mem_tips.mpr h)).elim
    exact ⟨v,mem_post.mpr hv,mem_desc.mpr ⟨h,hq⟩⟩
  refine Nat.le_antisymm (swept_post_le n s _) ?_
  by_contra! lt
  obtain ⟨x,hx⟩ := swept_nonempty n s hu
  obtain ⟨v,hv,_⟩ := child hx
  apply (decreases n s (mem_post.mp hv)).2
  intro y hy
  obtain ⟨w,hw,h⟩ := child hy
  have e := card_le_one_iff.mp (show (post B u).card ≤ 1 from Nat.le_of_lt_succ lt) hw hv
  exact e ▸ h

lemma swept_post_tip (n : net N X) (s : switching N A) (t : u ∈ tips X) :
    (post (swept N A X).arcs u).card = 0 := by
  obtain ⟨x,hx,rfl⟩ := tip_form t
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  have e := mem_post.mp hw
  have lt := decreases n s e
  obtain ⟨y,hy⟩ := swept_nonempty n s (swept_edge_verts n s e).2
  have eh := swept_desc n s (.inl x)
  rw [project,on_tip n s hx,label_singleton] at eh
  rw [eh] at lt
  exact lt.2 (singleton_subset_iff.mpr (mem_singleton.mp (lt.1 hy) ▸ hy))

lemma swept_net (n : net N X) (s : switching N A) (hx : X.Nonempty) : net (swept N A X) X := by
  let B := (swept N A X).arcs
  refine ⟨fun _ => swept_edge_verts n s, ?_, fun _ => swept_only, swept_root n s hx,
    ⟨fun v => X.card - (desc B X v).card, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨x,h,rfl⟩ := tip_form hu
    exact swept_tip n s h
  · rintro ⟨u,v⟩ h
    have lt := card_lt_card (decreases n s h)
    have le := card_le_card (sub_desc B X u)
    change (desc B X v).card < (desc B X u).card at lt
    change X.card - (desc B X u).card < X.card - (desc B X v).card
    omega
  · intro u hu
    have pre := swept_pre n s hu
    dsimp only
    split
    next h =>
      obtain ⟨x,hxe⟩ := card_eq_one.mp h
      have e : u = .inl x := by
        obtain ⟨v,hv,rfl⟩ := swept_vertex.mp hu
        have sub := (sub_desc A X v).trans hxe.subset
        have eq := eq_of_subset_of_card_le sub
          (by rw [card_singleton]; exact card_pos.mpr (mem_filter.mp hv).2)
        rw [project,eq,label_singleton]
      have root : u = (swept N A X).root := by
        change u = labelOf X
        rw [hxe,label_singleton,e]
      have tip : u ∈ tips X := by rw [hxe,e,mem_tips]; simp
      rw [ite_eq_left root] at pre
      exact ⟨root,tip,Prod.ext pre (swept_post_tip n s tip)⟩
    next h =>
      split
      next e =>
        have nt : u ∉ tips X := by
          intro ht
          obtain ⟨x,_,he⟩ := tip_form ht
          have eq : labelOf X = labelOf {x} := e.symm.trans (he.trans (label_singleton _).symm)
          exact h (card_eq_one.mpr ⟨x,label_eq.mp eq⟩)
        rw [ite_eq_left e] at pre
        exact ⟨nt,Prod.ext pre (swept_post_eq n s hu nt)⟩
      next e =>
        rw [ite_eq_right e] at pre
        split
        next t => exact Prod.ext pre (swept_post_tip n s t)
        next nt => exact Or.inl (Prod.ext pre (swept_post_eq n s hu nt))

/-- `thm:sweep` Removing empty clades and contracting equal clades gives a binary tree. -/
theorem Proof.normal_switching {N : Graph} {X : Finset ℕ} {A : Finset Arc}
    (n : net N X) (s : switching N A) (hx : X.Nonempty) :
    tree (swept N A X) X ∧ clades (swept N A X) (swept N A X).arcs X = clades N A X := by
  have valid := swept_net n s hx
  refine ⟨⟨hx,valid,?_⟩,swept_clades n s⟩
  rw [Proof.rank_eq_indegree_two valid,card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro v h
  obtain ⟨hv,c⟩ := mem_filter.mp h
  rw [swept_pre n s hv] at c
  split at c <;> omega

end
end CoupledClustersChallenge
