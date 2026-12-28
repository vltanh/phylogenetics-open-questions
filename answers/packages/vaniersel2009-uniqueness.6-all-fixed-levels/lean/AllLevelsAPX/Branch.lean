module

public import AllLevelsAPX.Layout

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

/-- Subdivide a single-parent entrance u → p by b, with new leaf t. -/
structure Bud (N : Network) (n k p : ℕ) where
  u : ℕ
  b : ℕ
  t : ℕ
  valid : Valid N n k
  edge : N.toGraph.rel u p
  single : N.toGraph.indeg p = 1
  branch : b ∉ N.V
  taxon : t ∉ N.V
  ne : b ≠ t

variable {N : Network} {n k p v a c : ℕ}

theorem bud_exists (valid : Valid N n k) (hp : p ∈ N.V) (deg : N.toGraph.indeg p = 1) :
    Nonempty (Bud N n k p) := by
  have ne : p ≠ N.root := fun eq => by rw [eq, valid.1.2.1] at deg; contradiction
  obtain ⟨u,_,e⟩ := (valid.1.2.2.2.2.1 _ hp).cases_tail.resolve_left ne
  let l := N.V.sup id
  have le (v : ℕ) (h : v ∈ N.V) : v ≤ l := le_sup (f := id) h
  exact ⟨⟨u,l+1,l+2,valid,e,deg,fun h => (Nat.lt_succ_self l).not_ge (le _ h),
    fun h => (by have := le _ h; omega), by omega⟩⟩

namespace Bud

variable (w : Bud N n k p)

def grow : Network :=
  ⟨⟨insert w.b (insert w.t N.V), N.root,
    (w.u,w.b)::(w.b,p)::(w.b,w.t)::(N.arcs.erase (w.u,p))⟩,
    fun i => if i = n then w.t else N.leaf i⟩

include w

theorem rt : rooted N.toGraph := w.valid.1
theorem source : w.u ∈ N.V := (w.rt.2.2.2.1 _ w.edge).1
theorem dest : p ∈ N.V := (w.rt.2.2.2.1 _ w.edge).2
theorem old (h : v ∈ N.V) : v ∈ w.grow.V := mem_insert_of_mem (mem_insert_of_mem h)
theorem nb (h : v ∈ N.V) : w.b ≠ v := fun eq => w.branch (eq ▸ h)
theorem nt (h : v ∈ N.V) : w.t ≠ v := fun eq => w.taxon (eq ▸ h)
theorem ub : w.grow.toGraph.rel w.u w.b := List.mem_cons_self ..
theorem bp : w.grow.toGraph.rel w.b p := List.mem_cons_of_mem _ (List.mem_cons_self ..)
theorem bt : w.grow.toGraph.rel w.b w.t := List.mem_cons_of_mem _
  (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem keep (e : N.toGraph.rel a c) (ne : (a,c) ≠ (w.u,p)) : w.grow.toGraph.rel a c :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    ((List.mem_erase_of_ne ne).mpr e)))

theorem edges (e : w.grow.toGraph.rel a c) :
    (a = w.u ∧ c = w.b) ∨ (a = w.b ∧ c = p) ∨ (a = w.b ∧ c = w.t) ∨
      ((a,c) ≠ (w.u,p) ∧ N.toGraph.rel a c) := by
  simpa only [Graph.rel, grow, List.mem_cons, Prod.mk.injEq,
    w.valid.2.1.mem_erase_iff] using e

theorem all_edges (e : w.grow.toGraph.rel a c) : a ∈ w.grow.V ∧ c ∈ w.grow.V := by
  have hb : w.b ∈ w.grow.V := mem_insert_self ..
  have ht : w.t ∈ w.grow.V := mem_insert_of_mem (mem_insert_self ..)
  rcases w.edges e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,h⟩
  · exact ⟨w.old w.source,hb⟩
  · exact ⟨hb,w.old w.dest⟩
  · exact ⟨hb,ht⟩
  · exact ⟨w.old (w.rt.2.2.2.1 _ h).1,w.old (w.rt.2.2.2.1 _ h).2⟩

theorem nd : w.grow.arcs.Nodup := by
  have no (x y : ℕ) (h : (x,y) ∈ N.arcs.erase (w.u,p)) : x ∈ N.V ∧ y ∈ N.V :=
    w.rt.2.2.2.1 _ (List.erase_subset h)
  have h1 : (w.u,w.b) ∉ N.arcs.erase (w.u,p) := fun h => w.branch (no _ _ h).2
  have h2 (a : ℕ) : (w.b,a) ∉ N.arcs.erase (w.u,p) := fun h => w.branch (no _ _ h).1
  simp [grow,w.valid.2.1.erase,h1,h2,(w.nb w.source).symm,(w.nt w.dest).symm]

theorem old_degrees (h : v ∈ N.V) :
    w.grow.toGraph.indeg v = N.toGraph.indeg v ∧ w.grow.toGraph.outdeg v = N.toGraph.outdeg v := by
  have perm := List.perm_cons_erase w.edge
  have i := (perm.filter fun e => e.2 == v).length_eq
  have o := (perm.filter fun e => e.1 == v).length_eq
  unfold Graph.indeg Graph.outdeg
  rw [i,o]
  simp [grow, w.nb h, w.nt h, List.filter_cons]
  split_ifs <;> simp

theorem fresh_degrees :
    w.grow.toGraph.indeg w.b = 1 ∧ w.grow.toGraph.outdeg w.b = 2 ∧
    w.grow.toGraph.indeg w.t = 1 ∧ w.grow.toGraph.outdeg w.t = 0 := by
  have deg (v : ℕ) (hv : v ∉ N.V) :
      (N.arcs.erase (w.u,p)).filter (fun e => e.2 == v) = [] ∧
      (N.arcs.erase (w.u,p)).filter (fun e => e.1 == v) = [] := by
    constructor <;> apply List.filter_eq_nil_iff.mpr <;> intro e he
    · exact by simpa using (show e.2 ≠ v from fun eq => hv (eq ▸ (w.rt.2.2.2.1 _ (List.erase_subset he)).2))
    · exact by simpa using (show e.1 ≠ v from fun eq => hv (eq ▸ (w.rt.2.2.2.1 _ (List.erase_subset he)).1))
  obtain ⟨ib,ob⟩ := deg _ w.branch
  obtain ⟨it,ot⟩ := deg _ w.taxon
  simp [grow,Graph.indeg,Graph.outdeg,w.ne,Ne.symm w.ne,(w.nb w.source).symm,
    (w.nt w.source).symm,(w.nb w.dest).symm,(w.nt w.dest).symm,ib,ob,it,ot]

theorem rail (path : Rail N a c) : Rail w.grow a c := by
  induction path with
  | refl => exact .refl
  | @tail x y _ e ih =>
    have deg : w.grow.toGraph.indeg y = 1 :=
      (w.old_degrees (w.rt.2.2.2.1 _ e.1).2).1.trans e.2
    by_cases eq : (x,y) = (w.u,p)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (ih.tail ⟨w.ub,w.fresh_degrees.1⟩).tail ⟨w.bp,deg⟩
    · exact ih.tail ⟨w.keep e.1 eq,deg⟩

theorem path (h : N.toGraph.anc a c) : w.grow.toGraph.anc a c := by
  induction h with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases eq : (x,y) = (w.u,p)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (ih.tail w.ub).tail w.bp
    · exact ih.tail (w.keep e eq)

def depth (v : ℕ) :=
  if v = w.b then 2 * height N.toGraph w.u + 1
  else if v = w.t then 2 * height N.toGraph w.u + 2
  else 2 * height N.toGraph v

theorem deeper (e : w.grow.toGraph.rel a c) : w.depth a < w.depth c := by
  have old (x : ℕ) (h : x ∈ N.V) : w.depth x = 2 * height N.toGraph x := by
    simp [depth, (w.nb h).symm, (w.nt h).symm]
  rcases w.edges e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,h⟩
  · rw [old _ w.source]; simp [depth]
  · rw [old _ w.dest]
    have := height_step w.rt w.edge
    simp only [depth, ↓reduceIte]
    omega
  · simp [depth, Ne.symm w.ne]
  · obtain ⟨ha,hc⟩ := w.rt.2.2.2.1 _ h
    rw [old _ ha, old _ hc]; exact Nat.mul_lt_mul_of_pos_left (height_step w.rt h) (by decide)

theorem rooted_grow : rooted w.grow.toGraph := by
  have up := w.old_degrees w.rt.1
  refine ⟨w.old w.rt.1,up.1.trans w.rt.2.1,up.2.trans w.rt.2.2.1,
    fun _ e => w.all_edges e,?_,?_⟩
  · intro v hv
    have old (x : ℕ) (h : x ∈ N.V) := w.path (w.rt.2.2.2.2.1 x h)
    rcases mem_insert.mp hv with rfl|h
    · exact (old _ w.source).tail w.ub
    rcases mem_insert.mp h with rfl|h
    · exact ((old _ w.source).tail w.ub).tail w.bt
    · exact old _ h
  · intro v _ loop
    have pathstep {x y : ℕ} (h : Relation.TransGen w.grow.toGraph.rel x y) :
        w.depth x < w.depth y := by
      induction h with
      | single e => exact w.deeper e
      | tail _ e ih => exact lt_trans ih (w.deeper e)
    exact (lt_irrefl _) (pathstep loop)

end Bud

end AllLevelsAPX
