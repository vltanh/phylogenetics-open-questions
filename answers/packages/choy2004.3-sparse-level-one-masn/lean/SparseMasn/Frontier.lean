module

public import SparseMasn.Active

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


variable {S B : Finset (Fin v)}

theorem First.source (f : N.First B x y) (k : x ∈ B) : x = y :=
  f.1.first.elim id (fun ⟨_,e,_⟩ => (e.1 k).elim)

theorem First.step (f : N.First B x y) (k : x ∉ B) : ∃ a, N.Edge x a ∧ N.First B a y :=
  f.1.first.elim (fun e => (k (e.symm ▸ f.2)).elim)
    (fun ⟨a,e,r⟩ => ⟨a,e.2,r,f.2⟩)

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d

theorem First.active (f : N.First (N.marks S) x y) : N.Active S x :=
  (mark_active d f.2).up (f.1.map id (fun e => e.2))

omit d in
theorem owner_at (a : x ∈ N.binary S) (free : x ∉ N.core S) :
    ∃ h, N.Active S h ∧ N.Hybrid h ∧ N.owner h = x := by
  by_contra bad
  apply free
  apply mem_union.mpr
  refine .inr (mem_sdiff.mpr ⟨a,?_⟩)
  intro k
  obtain ⟨h,b,t⟩ := mem_image.mp k
  exact bad ⟨h,(mem_filter.mp b).2.1,(mem_filter.mp b).2.2,t⟩

include lev

theorem quiet_arm (p : N.Gall (N.owner h) h l m) (ha : N.Active S h)
    (free : N.owner h ∉ N.marks S) (k : x ∈ l) :
    x ∉ N.marks S ∧ x ∉ N.binary S := by
  have ne : N.owner h ≠ x := fun z => (p.avoids d).1 (z.symm ▸ k)
  have outside : x ∉ N.core S := by
    intro e
    apply free
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨x,e,mem_image.mpr ⟨h,mem_filter.mpr
      ⟨mem_univ _,ha,p.hybrid d,N.owner h,l,m,p.left,p.right,p.ne,p.disjoint,.inl k⟩,rfl⟩⟩))
  have noOwner : ∀ g, N.Hybrid g → N.owner g ≠ x := by
    intro g hg eg
    obtain ⟨_,_,q⟩ := owner_gall d hg
    have eq := p.unique d lev q (.inr (.inl k)) (.inl eg.symm)
    exact ne (eq.symm ▸ eg)
  constructor
  · intro e
    obtain ⟨_,_,j⟩ := mem_biUnion.mp ((mem_union.mp e).resolve_left outside)
    obtain ⟨g,mem,he⟩ := mem_image.mp j
    exact noOwner g (mem_filter.mp mem).2.2.1 he
  · intro b
    obtain ⟨g,_,hy,he⟩ := owner_at b outside
    exact noOwner g hy he

theorem arm_run (p : N.Gall (N.owner h) h l m) (ha : N.Active S h)
    (free : N.owner h ∉ N.marks S) (f : N.First (N.marks S) (l.headD h) y) :
    N.First (N.marks S) h y := by
  have quiet := fun x hx => quiet_arm d lev p ha free (x := x) hx
  have walk := p.left
  clear p
  generalize N.owner h = u at walk
  induction l generalizing u with
  | nil => exact f
  | cons x l ih =>
    obtain ⟨out,nb⟩ := quiet _ (List.mem_cons_self ..)
    obtain ⟨a,e,t⟩ := f.step out
    obtain ⟨g,z,_⟩ := first_edge (l := l) walk.2
    have eq : a = l.headD h := by
      by_contra ne
      exact nb (active_split d e (t.active d) g (ha.up z) ne)
    exact ih (eq ▸ t) (fun _ i => quiet _ (List.mem_cons_of_mem _ i)) x walk.2

theorem arm_exit (p : N.Gall (N.owner h) h l m) (ha : N.Active S h)
    (free : N.owner h ∉ N.marks S) (e : N.Edge (N.owner h) a)
    (f : N.First (N.marks S) a y) : N.First (N.marks S) h y := by
  rcases p.children d e with rfl|rfl
  · exact arm_run d lev p ha free f
  · exact arm_run d lev p.swap ha free f

theorem first_unique (f : N.First (N.marks S) x y) (g : N.First (N.marks S) x a) :
    y = a := by
  induction x using WellFounded.induction
      (measure (fun x => #(N.descendants x))).wf with
  | h x ih =>
    by_cases hx : x ∈ N.marks S
    · exact (f.source hx).symm.trans (g.source hx)
    obtain ⟨b,e,t⟩ := f.step hx
    obtain ⟨c,w,z⟩ := g.step hx
    by_cases bc : b = c
    · exact ih b (down d e) t (bc.symm ▸ z)
    have k := active_split d e (t.active d) w (z.active d) bc
    obtain ⟨h,ha,hh,rfl⟩ := owner_at k (fun m => hx (core_subset m))
    obtain ⟨l,m,p⟩ := owner_gall d hh
    have lower : #(N.descendants h) < #(N.descendants (N.owner h)) := by
      obtain ⟨u,r,_⟩ := first_edge p.left
      apply lt_of_le_of_lt _ (down d u)
      exact card_le_card (fun _ hy => mem_desc.mpr (r.trans (mem_desc.mp hy)))
    exact ih h lower (arm_exit d lev p ha hx e t) (arm_exit d lev p ha hx w z)

theorem partition_exists (b : ℕ) (hb : 0 < b) : ∃ B, N.Partition b B := by
  obtain ⟨r,lt,h⟩ := sparse_seeds d lev b hb
  refine ⟨N.marks (N.seeds b r),?_,nearby_bound d lev seed_subset lt,
    fun f g => first_unique d lev f g⟩
  have c := Nat.mul_le_mul_left b (marks_cost d lev (N.seeds b r))
  rw [Nat.mul_left_comm b 4] at c
  omega

end Network

end SparseMasn
