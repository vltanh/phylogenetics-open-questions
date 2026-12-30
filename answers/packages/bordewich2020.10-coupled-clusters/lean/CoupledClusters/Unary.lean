module

public import CoupledClusters.Paths

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {N : Graph} {X : Finset ℕ} {A : Finset Arc} {u v w z : V} {x : ℕ}
variable {a b : V}

structure Reducible (N : Graph) (X : Finset ℕ) (v w : V) : Prop where
  valid : Loose N X
  node : v ∈ N.vertices
  thin : (pre N.arcs v).card ≤ 1
  child : post N.arcs v = {w}

lemma _root_.CoupledClusters.Loose.zero (h : Loose N X) : (pre N.arcs N.root).card = 0 :=
  (h.ins _ h.root).2.mpr rfl

lemma _root_.CoupledClusters.Loose.one_two (h : Loose N X) (m : v ∈ N.vertices) (p : v ≠ N.root) :
    (pre N.arcs v).card = 1 ∨ (pre N.arcs v).card = 2 := by
  obtain ⟨le,e⟩ := h.ins _ m
  have ne := mt e.mp p
  omega

lemma _root_.CoupledClusters.Loose.rank_eq (h : Loose N X) :
    rank N = (N.vertices.filter (fun v => (pre N.arcs v).card = 2)).card :=
  graph_incoming h.ends h.root h.zero (fun _ m p => h.one_two m p)

lemma _root_.CoupledClusters.Loose.path (h : Loose N X) (m : v ∈ N.vertices) : reaches N.arcs N.root v := by
  obtain ⟨d,hd⟩ := h.height
  induction v using WellFounded.induction (measure d).wf with
  | h v ih =>
    by_cases hr : v = N.root
    · rw [hr]; exact .refl
    have c := h.one_two m hr
    obtain ⟨u,k⟩ := card_pos.mp (show 0 < (pre N.arcs v).card by omega)
    have e := mem_pre.mp k
    exact .tail (ih u (hd (u,v) e) (h.ends _ e).1) e

lemma _root_.CoupledClusters.Loose.root_nonleaf (h : Loose N X) (big : 2 ≤ X.card) : N.root ∉ tips X := by
  intro ht
  have e := card_eq_zero.mp ((h.outs _ h.root).2.mpr ht)
  have all (x) (hx : x ∈ X) : N.root = .inl x := by
    rcases (h.path (h.leaves (mem_tips.mpr hx))).cases_head with t|⟨u,hu,_⟩
    · exact t
    exact (notMem_empty u (e ▸ mem_post.mpr hu)).elim
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
  exact ne (Sum.inl.inj ((all x hx).symm.trans (all y hy)))

lemma Reducible.arc (h : Reducible N X v w) : (v,w) ∈ N.arcs :=
  mem_post.mp (h.child.symm ▸ mem_singleton_self w)

lemma Reducible.after (h : Reducible N X v w) : w ∈ N.vertices :=
  (h.valid.ends _ h.arc).2

lemma Reducible.ne (h : Reducible N X v w) : v ≠ w := by
  obtain ⟨d,hd⟩ := h.valid.height
  exact fun e => ne_of_lt (hd _ h.arc) (congrArg d e)

lemma Reducible.only (h : Reducible N X v w) (e : (v,a) ∈ N.arcs) : a = w :=
  mem_singleton.mp (h.child ▸ mem_post.mpr e)

lemma Reducible.no_tip (h : Reducible N X v w) : v ∉ tips X := by
  intro m
  have z := (h.valid.outs _ h.node).2.mpr m
  rw [h.child,card_singleton] at z
  omega

lemma Reducible.no_back (h : Reducible N X v w) (e : (a,v) ∈ N.arcs) : a ≠ v ∧ a ≠ w := by
  obtain ⟨d,hd⟩ := h.valid.height
  have l : d a < d v := hd _ e
  exact ⟨fun eq => ne_of_lt l (congrArg d eq),
    fun eq => ne_of_lt (l.trans (hd (v,w) h.arc)) (congrArg d eq)⟩

lemma Reducible.no_root (h : Reducible N X v w) : w ≠ N.root := by
  intro e
  have m := mem_pre.mpr h.arc
  simp [e,card_eq_zero.mp h.valid.zero] at m

lemma Reducible.promote (h : Reducible N X v w) (r : v = N.root) :
    pre N.arcs w = {v} := by
  ext a
  rw [mem_singleton,mem_pre]
  refine ⟨?_,fun e => e.symm ▸ h.arc⟩
  intro e
  have p : reaches N.arcs v a := r.symm ▸ h.valid.path (h.valid.ends _ e).1
  rcases p.cases_head with eq|⟨u,m,q⟩
  · exact eq.symm
  obtain ⟨d,hd⟩ := h.valid.height
  have le := height_le hd q
  rw [h.only m] at le
  exact (not_lt_of_ge le (hd _ e)).elim

def skip (v w u : V) := if u = v then w else u

def shortcut (A : Finset Arc) (v w : V) :=
  (A.filter fun e => e.1 ≠ v ∧ (e.2 ≠ v ∨ (v,w) ∈ A)).image fun e => (e.1,skip v w e.2)

def shrink (N : Graph) (v w : V) : Graph :=
  ⟨N.vertices.erase v, shortcut N.arcs v w, skip v w N.root⟩

lemma mem_shortcut : (a,b) ∈ shortcut A v w ↔
    a ≠ v ∧ ((a,b) ∈ A ∧ b ≠ v ∨ (a,v) ∈ A ∧ (v,w) ∈ A ∧ b = w) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,m,e⟩ := mem_image.mp h
    obtain ⟨g,k,r⟩ := mem_filter.mp m
    change (x,skip v w y) = (a,b) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨k,?_⟩
    by_cases t : y = v
    · subst y
      exact Or.inr ⟨g,r.resolve_left (not_not.mpr rfl),by simp [skip]⟩
    exact Or.inl (by simpa [skip,t] using (And.intro g t))
  · rintro ⟨k,⟨g,r⟩|⟨g,m,rfl⟩⟩
    · exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨g,k,Or.inl r⟩,by simp [skip,r]⟩
    exact mem_image.mpr ⟨(a,v),mem_filter.mpr ⟨g,k,Or.inr m⟩,by simp [skip]⟩

lemma shortcut_mono (s : A ⊆ N.arcs) : shortcut A v w ⊆ shortcut N.arcs v w := by
  rintro ⟨a,b⟩ h
  obtain ⟨m,⟨h,r⟩|⟨h,e,t⟩⟩ := mem_shortcut.mp h
  · exact mem_shortcut.mpr ⟨m,Or.inl ⟨s h,r⟩⟩
  exact mem_shortcut.mpr ⟨m,Or.inr ⟨s h,s e,t⟩⟩

lemma Reducible.postEq (h : Reducible N X v w) (x : u ≠ v) :
    post (shortcut N.arcs v w) u = (post N.arcs u).image (skip v w) := by
  ext a
  simp only [mem_image,mem_post,mem_shortcut]
  constructor
  · rintro ⟨_,⟨m,e⟩|⟨m,_,rfl⟩⟩
    · exact ⟨a,m,by simp [skip,e]⟩
    exact ⟨v,m,by simp [skip]⟩
  · rintro ⟨b,m,rfl⟩
    by_cases e : b = v
    · exact ⟨x,Or.inr ⟨e ▸ m,h.arc,by simp [skip,e]⟩⟩
    exact ⟨x,Or.inl (by simp [skip,e,m])⟩

lemma Reducible.other_pre (h : Reducible N X v w) (s : A ⊆ N.arcs)
    (m : u ≠ v) (r : u ≠ w) : pre (shortcut A v w) u = pre A u := by
  ext a
  rw [mem_pre,mem_pre,mem_shortcut]
  refine ⟨?_,fun e => ⟨fun eq => r (h.only (eq ▸ s e)),Or.inl ⟨e,m⟩⟩⟩
  rintro ⟨_,⟨e,_⟩|⟨_,_,eq⟩⟩
  · exact e
  exact (r eq).elim

lemma Reducible.child_pre (h : Reducible N X v w) (s : A ⊆ N.arcs) (r : (v,w) ∈ A) :
    pre (shortcut A v w) w = (pre A w).erase v ∪ pre A v := by
  ext a
  simp only [mem_union,mem_erase,mem_pre,mem_shortcut]
  constructor
  · rintro ⟨m,⟨e,_⟩|⟨e,_⟩⟩
    · exact Or.inl ⟨m,e⟩
    exact Or.inr e
  rintro (⟨m,e⟩|e)
  · exact ⟨m,Or.inl ⟨e,h.ne.symm⟩⟩
  exact ⟨(h.no_back (s e)).1,Or.inr ⟨e,r,trivial⟩⟩

lemma Reducible.off_pre (h : Reducible N X v w) (r : (v,w) ∉ A) :
    pre (shortcut A v w) w = pre A w := by
  ext a
  rw [mem_pre,mem_pre,mem_shortcut]
  constructor
  · rintro ⟨_,⟨e,_⟩|⟨_,e,_⟩⟩
    · exact e
    exact (r e).elim
  exact fun e => ⟨fun eq => r (eq ▸ e),Or.inl ⟨e,h.ne.symm⟩⟩

lemma Reducible.pre_le (h : Reducible N X v w) (m : u ≠ v) :
    (pre (shrink N v w).arcs u).card ≤ (pre N.arcs u).card := by
  change (pre (shortcut N.arcs v w) u).card ≤ _
  by_cases e : u = w
  · subst u
    rw [h.child_pre Subset.rfl h.arc]
    apply le_trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_pre.mpr h.arc)]
    have p := card_pos.mpr (show (pre N.arcs w).Nonempty from ⟨v,mem_pre.mpr h.arc⟩)
    have := h.thin
    omega
  rw [h.other_pre Subset.rfl m e]

lemma Reducible.out_spec (h : Reducible N X v w) (hu : u ∈ (shrink N v w).vertices) :
    (post (shrink N v w).arcs u).card ≤ (post N.arcs u).card ∧
    ((post (shrink N v w).arcs u).card = 0 ↔ u ∈ tips X) := by
  obtain ⟨m,b⟩ := mem_erase.mp hu
  change (post (shortcut N.arcs v w) u).card ≤ _ ∧
    ((post (shortcut N.arcs v w) u).card = 0 ↔ _)
  rw [h.postEq m]
  exact ⟨card_image_le,by rw [card_eq_zero,image_eq_empty,← card_eq_zero,(h.valid.outs _ b).2]⟩

end
end CoupledClustersChallenge
