module

public import CoupledClusters.Unary

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V} {x : ℕ}
variable {a b : V}

lemma Reducible.nonchild_root (_h : Reducible N X v w) (m : u ≠ v) (k : u ≠ w) :
    u = (shrink N v w).root ↔ u = N.root := by
  change u = skip v w N.root ↔ _
  by_cases r : N.root = v
  · simp [skip,r,k,m]
  simp [skip,r]

lemma Reducible.child_root (h : Reducible N X v w) :
    w = (shrink N v w).root ↔ v = N.root := by
  change w = skip v w N.root ↔ _
  by_cases r : N.root = v
  · simp [skip,r]
  simp [skip,r,h.no_root,Ne.symm r]

lemma Reducible.zero_iff (h : Reducible N X v w) (hu : u ∈ (shrink N v w).vertices) :
    (pre (shrink N v w).arcs u).card = 0 ↔ u = (shrink N v w).root := by
  obtain ⟨m,a⟩ := mem_erase.mp hu
  change (pre (shortcut N.arcs v w) u).card = 0 ↔ _
  by_cases k : u = w
  · subst u
    rw [h.child_root,h.child_pre Subset.rfl h.arc]
    constructor
    · intro zero
      exact (h.valid.ins _ h.node).2.mp (Nat.eq_zero_of_le_zero
        ((card_le_card subset_union_right).trans zero.le))
    intro r
    rw [h.promote r,erase_singleton,empty_union]
    exact (h.valid.ins _ h.node).2.mpr r
  rw [h.nonchild_root m k,h.other_pre Subset.rfl m k,(h.valid.ins _ a).2]

lemma Reducible.clean (h : Reducible N X v w) : Loose (shrink N v w) X := by
  refine ⟨?_,?_,fun x m => h.valid.only x (mem_erase.mp m).2,?_,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩ m
    obtain ⟨ne,⟨e,p⟩|⟨e,_,rfl⟩⟩ := mem_shortcut.mp m
    · exact ⟨mem_erase.mpr ⟨ne,(h.valid.ends _ e).1⟩,mem_erase.mpr ⟨p,(h.valid.ends _ e).2⟩⟩
    exact ⟨mem_erase.mpr ⟨ne,(h.valid.ends _ e).1⟩,mem_erase.mpr ⟨h.ne.symm,h.after⟩⟩
  · intro a ha
    exact mem_erase.mpr ⟨fun e => h.no_tip (e ▸ ha),h.valid.leaves ha⟩
  · change skip v w N.root ∈ N.vertices.erase v
    by_cases r : N.root = v
    · rw [skip,ite_eq_left r]; exact mem_erase.mpr ⟨h.ne.symm,h.after⟩
    rw [skip,ite_eq_right r]; exact mem_erase.mpr ⟨r,h.valid.root⟩
  · obtain ⟨d,hd⟩ := h.valid.height
    refine ⟨d,?_⟩
    rintro ⟨a,b⟩ m
    obtain ⟨_,⟨e,_⟩|⟨e,r,rfl⟩⟩ := mem_shortcut.mp m
    · exact hd _ e
    exact (hd _ e).trans (hd _ r)
  · intro u hu
    obtain ⟨x,y⟩ := mem_erase.mp hu
    exact ⟨(h.pre_le x).trans (h.valid.ins _ y).1,h.zero_iff hu⟩
  · intro u hu
    obtain ⟨a,b⟩ := h.out_spec hu
    exact ⟨a.trans (h.valid.outs _ (mem_erase.mp hu).2).1,b⟩
  intro u hu deg
  obtain ⟨p,b⟩ := mem_erase.mp hu
  have two := Nat.le_antisymm (h.valid.ins _ b).1 (deg ▸ h.pre_le p)
  have one := h.valid.merge _ b two
  obtain ⟨a,z⟩ := h.out_spec hu
  have nz := mt z.mp (mt (h.valid.outs _ b).2.mpr (by omega : (post N.arcs u).card ≠ 0))
  omega

lemma Reducible.cost (h : Reducible N X v w) : rank (shrink N v w) ≤ rank N := by
  rw [h.clean.rank_eq,h.valid.rank_eq]
  apply card_le_card
  intro u hu
  obtain ⟨m,deg⟩ := mem_filter.mp hu
  obtain ⟨p,b⟩ := mem_erase.mp m
  exact mem_filter.mpr ⟨b,Nat.le_antisymm (h.valid.ins _ b).1 (deg ▸ h.pre_le p)⟩

lemma Reducible.switched (h : Reducible N X v w) (s : switching N A) :
    switching (shrink N v w) (shortcut A v w) := by
  refine ⟨shortcut_mono s.1,?_⟩
  intro u hu hr
  obtain ⟨p,m⟩ := mem_erase.mp hu
  by_cases k : u = w
  · subst u
    have r := mt h.child_root.mpr hr
    have deg := s.2 w h.after h.no_root
    by_cases e : (v,w) ∈ A
    · rw [h.child_pre s.1 e]
      have empty := card_eq_zero.mp
        ((card_erase_of_mem (mem_pre.mpr e)).trans (by rw [deg]))
      rw [empty,empty_union,s.2 v h.node r]
    rw [h.off_pre e,deg]
  rw [h.other_pre s.1 p k,s.2 _ m (mt (h.nonchild_root p k).mpr hr)]

lemma lift_short (p : reaches (shortcut A v w) a b) : reaches A a b := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨_,⟨m,_⟩|⟨m,k,rfl⟩⟩ := mem_shortcut.mp e
    · exact ih.tail m
    exact (ih.tail m).tail k

lemma Reducible.project_short (h : Reducible N X v w) (s : A ⊆ N.arcs) (ne : b ≠ v)
    (p : reaches A a b) : reaches (shortcut A v w) (skip v w a) b := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => rw [skip,ite_eq_right ne]; exact .refl
  | @head a c m q ih =>
    by_cases k : a = v
    · subst a
      have e := h.only (s m)
      subst c
      simpa [skip,h.ne.symm] using ih
    rw [skip,ite_eq_right k]
    by_cases r : c = v
    · subst c
      obtain ⟨z,n,_⟩ := q.cases_head.resolve_left (Ne.symm ne)
      have eq := h.only (s n)
      subst z
      rw [skip,ite_eq_left rfl] at ih
      exact .head (mem_shortcut.mpr ⟨k,Or.inr ⟨m,n,rfl⟩⟩) ih
    rw [skip,ite_eq_right r] at ih
    exact .head (mem_shortcut.mpr ⟨k,Or.inl ⟨m,r⟩⟩) ih

lemma Reducible.same_clades (h : Reducible N X v w) (s : switching N A) :
    clades N A X ⊆ clades (shrink N v w) (shortcut A v w) X := by
  intro C hc
  obtain ⟨m,lt,nt⟩ := mem_filter.mp hc
  obtain ⟨a,ha,rfl⟩ := mem_image.mp m
  have ne {x} (hx : x ∈ X) : Sum.inl x ≠ v := fun eq => h.no_tip (eq ▸ mem_tips.mpr hx)
  have inside : skip v w a ∈ (shrink N v w).vertices := by
    by_cases k : a = v
    · rw [skip,ite_eq_left k]; exact mem_erase.mpr ⟨h.ne.symm,h.after⟩
    rw [skip,ite_eq_right k]; exact mem_erase.mpr ⟨k,ha⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨skip v w a,inside,?_⟩,lt,nt⟩
  ext x
  rw [mem_desc,mem_desc]
  refine ⟨?_,fun p => ⟨p.1,h.project_short s.1 (ne p.1) p.2⟩⟩
  rintro ⟨hx,p⟩
  refine ⟨hx,?_⟩
  have q := lift_short p
  by_cases k : a = v
  · subst a
    rw [skip,ite_eq_left rfl] at q
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (desc A X v).card from lt_of_lt_of_le (by decide) lt)
    obtain ⟨y',m,_⟩ := (mem_desc.mp hy).2.cases_head.resolve_left (Ne.symm (ne (mem_desc.mp hy).1))
    exact .head (h.only (s.1 m) ▸ m) q
  rwa [skip,ite_eq_right k] at q

lemma Loose_done (h : Loose N X) (big : 2 ≤ X.card)
    (normal : ∀ v w, ¬ Reducible N X v w) : net N X := by
  refine ⟨h.ends,h.leaves,h.only,h.root,h.height,?_⟩
  intro u hu
  have yes (m : u ∉ tips X) (le : (pre N.arcs u).card ≤ 1) : (post N.arcs u).card = 2 := by
    obtain ⟨c,e⟩ := h.outs _ hu
    have ne := mt e.mp m
    by_contra k
    obtain ⟨w,ew⟩ := card_eq_one.mp (by omega : (post N.arcs u).card = 1)
    exact normal _ _ ⟨h,hu,le,ew⟩
  dsimp only
  rw [ite_eq_right (by omega : X.card ≠ 1)]
  split
  next r =>
    subst u
    have nt := h.root_nonleaf big
    exact ⟨nt,Prod.ext h.zero (yes nt (by rw [h.zero]; decide))⟩
  next r =>
    split
    next tip =>
      have z := (h.outs _ hu).2.mpr tip
      rcases h.one_two hu r with one|two
      · exact Prod.ext one z
      have := h.merge _ hu two
      omega
    next nt =>
      rcases h.one_two hu r with one|two
      · exact Or.inl (Prod.ext one (yes nt one.le))
      exact Or.inr (Prod.ext two (h.merge _ hu two))

/-- `thm:clean` Unary contraction preserves displays and never raises rank. -/
theorem Proof.cleanup {N : Graph} {X : Finset ℕ} (h : Loose N X) (big : 2 ≤ X.card) :
    ∃ M, net M X ∧ rank M ≤ rank N ∧ ∀ t, Displays N X t → Displays M X t := by
  induction N using WellFounded.induction (measure (fun N : Graph => N.vertices.card)).wf with
  | h N ih =>
    by_cases stop : ∀ v w, ¬ Reducible N X v w
    · exact ⟨N,Loose_done h big stop,le_rfl,fun _ m => m⟩
    obtain ⟨v,m⟩ := not_forall.mp stop
    obtain ⟨w,m⟩ := not_forall.mp m
    have p := Classical.byContradiction m
    obtain ⟨M,n,c,d⟩ := ih (shrink N v w) (card_lt_card (erase_ssubset p.node)) p.clean
    refine ⟨M,n,c.trans p.cost,?_⟩
    rintro t ⟨A,s,r⟩
    exact d t ⟨_,p.switched s,r.trans (p.same_clades s)⟩

end
end CoupledClustersChallenge
