module

public import ReticulateTargets.Trees

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {r t : ℕ}

lemma Atom.cycle (a : N.Atom) (f : N.E x y) (hy : y ∉ N.leaves) :
    (x,y) ∈ cycleArcs N := mem_cycle.mpr ⟨f,fun b => hy (a _ b)⟩

lemma Atom.path (a : N.Atom) (p : N.Reaches x y) (hy : y ∉ N.leaves) :
    UPath (cycleArcs N) x y := by
  induction p with
  | refl => exact .refl
  | tail _ f ih => exact (ih f.not_leaf).tail (Or.inl (a.cycle f hy))

lemma Atom.unique (a : N.Atom) (h : LevelOne N) (r : x ∈ N.reticulations)
    (s : y ∈ N.reticulations) : x = y := by
  by_contra ne
  apply h.2 _ r _ s ne
  have p := a.path (h.1.reachable (mem_ret.mp r).1) (fun l => leaf_not_ret h.1 l r)
  have q := a.path (h.1.reachable (mem_ret.mp s).1) (fun l => leaf_not_ret h.1 l s)
  exact strict_of_ne (p.rev.trans q) ne

structure Gall (N : Network) (r : ℕ) : Prop where
  level : LevelOne N
  atom : N.Atom
  hybrid : r ∈ N.reticulations

lemma Atom.cases (a : N.Atom) (h : LevelOne N) : N.Tree ∨ ∃ r, N.Gall r := by
  by_cases t : N.reticulations = ∅
  · exact Or.inl ⟨h.1,t⟩
  obtain ⟨r,m⟩ := ne_empty_iff_nonempty.mp t
  exact Or.inr ⟨_,h,a,m⟩

lemma Atom.shallow (a : N.Atom) (t : N.Tree) (f : N.E x y) : y ∈ N.leaves := by
  apply a (x,y)
  apply single_bridge t.1 f
  intro z hz
  have step {u} (e : N.E u z) : N.inDegree z = 1 :=
    (binary_child t.1 e).resolve_right (by simp [t.2])
  rcases hz.cases_tail with eq|⟨_,_,e⟩
  · subst z;exact step f
  exact step e

namespace Gall
variable (g : N.Gall r)
include g

lemma binary : N.Binary := g.level.1

lemma unique (e : x ∈ N.reticulations) : x = r := g.atom.unique g.level e g.hybrid

lemma ret : N.reticulations = {r} := by
  ext a
  rw [mem_singleton]
  exact ⟨g.unique,fun e => e.symm ▸ g.hybrid⟩

lemma nonroot : r ≠ N.root := ret_nonroot g.binary g.hybrid

lemma hybrid_open : r ∉ N.leaves := fun h => leaf_not_ret g.binary h g.hybrid

lemma tree_child (e : N.E x y) (ne : y ≠ r) : N.inDegree y = 1 :=
  (binary_child g.binary e).resolve_right fun h => ne (g.unique h)

lemma nonempty : N.arcs ≠ ∅ := by
  obtain ⟨_,e⟩ := g.binary.parent (mem_ret.mp g.hybrid).1 g.nonroot
  exact ne_empty_iff_nonempty.mpr ⟨_,e⟩

lemma flow (hv : v ∈ N.nodes) (hn : v ∉ N.leaves) : N.Reaches v r := by
  by_cases root : v = N.root
  · rw [root];exact g.binary.reachable (mem_ret.mp g.hybrid).1
  obtain ⟨u,f⟩ := g.binary.parent hv root
  by_contra no
  apply hn (g.atom (u,v) (single_bridge g.binary f ?_))
  intro w p
  have nr : w ≠ r := fun e => no (e ▸ p)
  rcases p.cases_tail with e|⟨_,_,e⟩
  · subst w;exact g.tree_child f nr
  exact g.tree_child e nr

lemma below (e : N.E r y) : y ∈ N.leaves := by
  by_contra no
  exact g.binary.clean.no_back e (g.flow e.right no)

lemma child : ∃ y ∈ N.leaves, N.E r y := by
  obtain ⟨y,d⟩ := out_one.mp (ret_degree g.binary g.hybrid)
  have e := (children_unique.mp d y).mpr rfl
  exact ⟨y,g.below e,e⟩

lemma fork (hv : v ∈ N.nodes) (hn : v ∉ N.leaves) (ne : v ≠ r) :
    N.outDegree v = 2 := by
  have h₁ : N.inDegree v ≠ 2 := fun h => ne (g.unique (mem_ret.mpr ⟨hv,h⟩))
  have h₂ : N.outDegree v ≠ 0 := fun h => hn (mem_leaf.mpr ⟨hv,h⟩)
  have := g.binary.degrees hv
  omega

lemma outsider (hv : v ∈ N.nodes) (hn : v ∉ N.leaves) (ne : v ≠ N.root) :
    ∃ u, N.E u r ∧ ¬N.Reaches v u := by
  obtain ⟨w,f⟩ := g.binary.parent hv ne
  by_contra! bad
  apply hn (g.atom (w,v) ((bridge_iff g.binary f).mpr ?_))
  intro a b e q p
  have br : b ≠ r := by rintro rfl;exact q (bad _ e)
  have d := g.tree_child e br
  rcases p.cases_tail with eq|⟨_,st,t⟩
  · subst b
    exact Prod.ext ((parents_unique.mp (parent_of_one d f) _).mp e) rfl
  have eq := (parents_unique.mp (parent_of_one d t) _).mp e
  exact (q (eq.symm ▸ st)).elim
end Gall

lemma one_branch (c : N.Clean)
    (q : ∀ ⦃u w t⦄, N.Reaches v u → N.Reaches v w → N.E u t → N.E w t → u = w)
    (f : N.E v x) (e : N.E v y) (p : N.Reaches x z) (s : N.Reaches y z) : x = y := by
  induction p with
  | refl =>
    rcases s.cases_tail with eq|⟨w,h,g⟩
    · exact eq
    have he := q .refl (e.desc.trans h) f g
    exact (c.no_back e (he.symm ▸ h)).elim
  | @tail a b h k ih =>
    rcases s.cases_tail with eq|⟨w,t,g⟩
    · subst b
      have he := q .refl (f.desc.trans h) e k
      exact (c.no_back f (he.symm ▸ h)).elim
    have he := q (f.desc.trans h) (e.desc.trans t) k g
    exact ih (he.symm ▸ t)

namespace Gall
variable (g : N.Gall r)
include g

lemma nontwin (hv : v ∈ N.nodes) (hn : v ∉ N.leaves) (ne : v ≠ N.root)
    (f : N.E v x) (e : N.E v y) (hx : x ∉ N.leaves) (hy : y ∉ N.leaves) : x = y := by
  obtain ⟨a,k,bad⟩ := g.outsider hv hn ne
  apply one_branch g.binary.clean _ f e (g.flow f.right hx) (g.flow e.right hy)
  intro u w t pu pw eu ew
  by_cases eq : t = r
  · subst t
    obtain ⟨b,c,nb,hp⟩ := in_two.mp (mem_ret.mp g.hybrid).2
    have z (y : ℕ) (e : N.E y r) : y = b ∨ y = c := by
      have := mem_parents.mpr e
      simpa [hp] using this
    have h₁ : u ≠ a := fun e => bad (e ▸ pu)
    have h₂ : w ≠ a := fun e => bad (e ▸ pw)
    have := z a k
    have := z u eu
    have := z w ew
    grind
  exact (parents_unique.mp (parent_of_one (g.tree_child eu eq) ew) _).mp eu

lemma side (hv : v ∈ N.nodes) (hn : v ∉ N.leaves) (ne : v ≠ N.root) (nr : v ≠ r) :
    ∃ a u, N.E v a ∧ N.E v u ∧ a ∈ N.leaves ∧ u ∉ N.leaves := by
  rcases (g.flow hv hn).cases_head with eq|⟨u,f,k⟩
  · exact (nr eq).elim
  have h : u ∉ N.leaves := fun l => g.hybrid_open ((leaf_stop l k) ▸ l)
  obtain ⟨a,neq,e⟩ := other_child (g.fork hv hn nr) f
  exact ⟨_,_,e,f,by by_contra b;exact neq (g.nontwin hv hn ne f e h b),h⟩

lemma root_child (e : N.E N.root x) : x ∉ N.leaves := by
  intro l
  obtain ⟨v,neq,f⟩ := other_child (g.binary.root_two g.nonempty) e
  have only {u} (p : N.Reaches N.root u) (n : u ∉ N.leaves) :
      u = N.root ∨ N.Reaches v u := by
    rcases p.cases_head with eq|⟨w,h,k⟩
    · exact Or.inl eq.symm
    have t := mem_children.mpr h
    rw [pair_children g.binary e f neq,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl
    · exact (n ((leaf_stop l k) ▸ l)).elim
    exact Or.inr k
  have p := (only (g.binary.reachable (mem_ret.mp g.hybrid).1)
    g.hybrid_open).resolve_left g.nonroot
  have hn : v ∉ N.leaves := fun m => g.hybrid_open ((leaf_stop m p) ▸ m)
  obtain ⟨u,z,ou⟩ := g.outsider f.right hn (f.nonroot g.binary.clean)
  have eu := (only (g.binary.reachable z.left) z.not_leaf).resolve_right ou
  subst u
  have t := mem_children.mpr z
  rw [pair_children g.binary e f neq,mem_insert,mem_singleton] at t
  have eq := t.resolve_left (fun t => g.hybrid_open (t.symm ▸ l))
  subst v
  obtain ⟨w,d,k⟩ := other_parent (mem_ret.mp g.hybrid).2 z
  exact g.binary.clean.no_back k ((only (g.binary.reachable k.left) k.not_leaf).resolve_left d.symm)

lemma no_cherry (f : N.E v x) (e : N.E v y) (a : x ∈ N.leaves)
    (b : y ∈ N.leaves) : x = y := by
  by_contra c
  have k := pair_children g.binary f e c
  have nr : v ≠ r := by
    rintro rfl
    have hp := ret_degree g.binary g.hybrid
    simp [outDegree,k,c] at hp
  rcases (g.flow f.left f.not_leaf).cases_head with eq|⟨w,h,p⟩
  · exact nr eq
  have hw := mem_children.mpr h
  rw [k,mem_insert,mem_singleton] at hw
  have l : w ∈ N.leaves := hw.elim (fun t => t.symm ▸ a) (fun t => t.symm ▸ b)
  exact g.hybrid_open ((leaf_stop l p) ▸ l)

lemma terminal : ∃ v a, N.E v r ∧ N.E v a ∧ a ∈ N.leaves := by
  obtain ⟨x,y,c,hp⟩ := in_two.mp (mem_ret.mp g.hybrid).2
  have f : N.E x r := mem_parents.mp (by simp [hp])
  have e : N.E y r := mem_parents.mp (by simp [hp])
  have pick (u : ℕ) (k : N.E u r) (n : u ≠ N.root) :
      ∃ v a, N.E v r ∧ N.E v a ∧ a ∈ N.leaves := by
    obtain ⟨a,_,h,_,l,_⟩ := g.side k.left k.not_leaf n (g.binary.clean.ne k)
    exact ⟨_,_,k,h,l⟩
  by_cases h : x = N.root
  · exact pick _ e (fun k => c (h.trans k.symm))
  exact pick _ f h

lemma first {p : Pair} (k : N.PickAt p e) :
    e.2 = r ∧ N.E r p.1 ∧ N.E e.1 p.2 ∧ N.E e.1 r := by
  obtain ⟨u,v,a,b,alt⟩ := k.bases
  have f := (parents_unique.mp a _).mpr rfl
  have z := (parents_unique.mp b _).mpr rfl
  rcases alt with ⟨rfl,_⟩|⟨_,d,q,rfl⟩
  · exact (k.ne (g.no_cherry f z k.first k.second)).elim
  have eq := g.unique (mem_ret.mpr ⟨f.left,d⟩)
  subst u
  exact ⟨rfl,f,z,q⟩

lemma after {p : Pair} (k : N.PickAt p e) : (N.pick p).Tree :=
  ⟨k.binary g.binary,subset_empty.mp (by simpa [g.ret,(g.first k).1] using k.ret g.binary)⟩

lemma row : ∃ S, MinimalReduction N S ∧ TreeChildSequence S := by
  obtain ⟨v,a,f,z,b⟩ := g.terminal
  obtain ⟨x,l,k⟩ := g.child
  have ne : x ≠ a := by
    rintro rfl
    exact g.binary.clean.ne f ((parents_unique.mp (k.leaf_column g.binary l) v).mp z)
  have p : N.PickAt (x,a) (v,r) :=
    ⟨ne,l,b,r,v,k.leaf_column g.binary l,z.leaf_column g.binary b,
      Or.inr ⟨(g.binary.clean.ne f).symm,(mem_ret.mp g.hybrid).2,f,rfl⟩⟩
  obtain ⟨S,m,no⟩ := (g.after p).row x
  exact ⟨(x,a)::S,m.cons g.binary p.changes,
    by rw [TreeChildSequence];exact ⟨no,(g.after p).tc m⟩⟩

end Gall

end
end Network
end ReticulateTargets
