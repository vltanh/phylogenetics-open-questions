module

public import ReticulateTargets.Algorithm

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

namespace Network
variable {N M B H : Network} {x y u v r : ℕ} {e : Arc} {p : Pair}

/-- Every suppressible vertex has a leaf as its only child. -/
def AboveLeaves (N : Network) : Prop := ∀ u v, N.Can u v → v ∈ N.leaves

lemma PickAt.above (k : N.PickAt p e) (h : N.Binary) : (N.trim e).AboveLeaves := by
  obtain ⟨a,b,ha,hb,q⟩ := k.bases
  have ea := (parents_unique.mp ha _).mpr rfl
  have eb := (parents_unique.mp hb _).mpr rfl
  have f : N.E e.1 p.2 := by
    rcases q with ⟨rfl,rfl⟩|⟨_,_,_,rfl⟩ <;> exact eb
  have g : e.2 ≠ p.2 := by
    rcases q with ⟨_,rfl⟩|⟨_,_,_,rfl⟩
    · exact k.ne
    change a ≠ p.2
    exact fun eq => ea.not_leaf (eq.symm ▸ k.second)
  intro u v c
  have keep {z} (l : z ∈ N.leaves) (a : v = z) : v ∈ (N.trim e).leaves :=
    mem_leaf.mpr ⟨c.edge.right,Nat.eq_zero_of_le_zero
      (((N.trim_below e).out_le v).trans (by rw [a,(mem_leaf.mp l).2]))⟩
  by_cases b : e.1 = u
  · apply keep k.second
    symm
    apply c.only
    exact trim_edge.mpr ⟨fun t => g t.2.symm,b ▸ f⟩
  by_cases a : e.2 = u
  · have hc := (N.trim_below e).edge c.edge
    rcases q with ⟨_,rfl⟩|⟨_,_,_,rfl⟩
    · exact (hc.not_leaf (a ▸ k.first)).elim
    apply keep k.first
    symm
    apply c.only
    exact trim_edge.mpr ⟨fun t => b t.1.symm,a ▸ ea⟩
  have old : N.Can u v := by
    refine ⟨by rw [← trim_others (N := N) (y := e.2) b];exact c.out,?_⟩
    rcases c.incoming with r|i
    · exact Or.inl r
    right
    rw [inDegree,← trim_sources (N := N) (x := e.1) a]
    exact i
  exact (h.stable u v old).elim

lemma AboveLeaves.splice (d : N.AboveLeaves) (b : N.Rooted) (c : N.Can x y) :
    (N.splice x y).AboveLeaves := by
  intro u v k
  rw [c.leaves b]
  have hy := d x y c
  by_contra nv
  have nx := (splice_edge.mp k.edge).1
  have ny : u ≠ y := fun eq => k.edge.not_leaf (by rw [c.leaves b,eq];exact hy)
  have vy : v ≠ y := fun eq => nv (eq.symm ▸ hy)
  apply nv
  apply d u
  constructor
  · apply children_unique.mpr
    intro t
    constructor
    · intro h
      have e := k.only (splice_edge.mpr ⟨nx,t,h,rfl⟩)
      by_cases tx : t = x
      · exact (vy (by simpa [remap,tx] using e.symm)).elim
      simpa [remap,tx] using e
    rintro rfl
    exact ((splice_edge' (b.toClean.ne c.edge)).mp k.edge).2.2.resolve_right
      (fun w => vy w.2)
  rcases k.incoming with a|a
  · left
    change u = remap x y N.root at a
    by_cases ex : N.root = x
    · exact (ny (by simpa [remap,ex] using a)).elim
    simpa [remap,ex] using a
  right
  rw [inDegree,splice_parents (b.toClean.ne c.edge) c nx,ite_eq_right ny] at a
  exact a

lemma Moves.leaf_parent (m : N.Moves M) (d : N.AboveLeaves)
    (q : r ∈ N.reticulations) (f : N.E r x) (l : x ∈ N.leaves) :
    M.AboveLeaves ∧ r ∈ M.reticulations ∧ M.E r x := by
  induction m with
  | refl => exact ⟨d,q,f⟩
  | tail m w ih =>
    obtain ⟨h,u,v,c,rfl⟩ := w
    obtain ⟨a,t,e⟩ := ih
    have ru : r ≠ u := by
      rintro rfl
      have deg := (mem_ret.mp t).2
      rcases c.incoming with eq|eq
      · rw [eq,indeg_zero.mpr h.root] at deg;contradiction
      omega
    have rv : r ≠ v := fun eq => e.not_leaf (eq.symm ▸ a u v c)
    have xu : x ≠ u := fun eq => c.edge.not_leaf (by rw [Moves.leaves m,← eq];exact l)
    have z := (splice_edge' (h.toClean.ne c.edge) (u := r) (v := x)).mpr
      ⟨ru,xu,Or.inl e⟩
    refine ⟨a.splice h c,mem_ret.mpr ⟨z.left,?_⟩,z⟩
    rw [inDegree,splice_parents (h.toClean.ne c.edge) c ru,ite_eq_right rv]
    exact (mem_ret.mp t).2

lemma PickAt.leaf_parent (k : N.PickAt p e) (h : N.Binary) (q : r ∈ N.reticulations)
    (f : N.E r x) (l : x ∈ N.leaves) (ne : p.1 ≠ x) :
    r ∈ (N.pick p).reticulations ∧ (N.pick p).E r x := by
  have u : r ≠ e.1 := by
    intro eq
    have d := ret_degree h q
    rw [eq,(k.legal h).1] at d
    contradiction
  have v : e.2 ≠ r := by
    obtain ⟨a,b,ha,_,⟨_,rfl⟩|⟨_,_,_,rfl⟩⟩ := k.bases
    · exact fun eq => f.not_leaf (eq ▸ k.first)
    intro eq
    exact ne ((children_unique.mp (child_of_one (ret_degree h q) f) _).mp
      (eq ▸ (parents_unique.mp ha _).mpr rfl))
  have g : (N.trim e).E r x := trim_edge.mpr ⟨fun z => u z.1,f⟩
  have t : r ∈ (N.trim e).reticulations := mem_ret.mpr ⟨g.left,by
    rw [inDegree,trim_sources v];exact (mem_ret.mp q).2⟩
  have y := k.keep h l (Ne.symm ne)
  rw [(k.moves h).1.leaves] at y
  exact ((k.moves h).1.leaf_parent (k.above h) t g y).2

end Network

open Network

variable {N M B H : Network} {x y r : ℕ}

lemma hybrid_leaf_lock (h : N.Binary) (q : r ∈ N.reticulations)
    (f : N.E r x) (l : x ∈ N.leaves) : Locked N x := by
  refine ⟨l,?_⟩
  intro S m t
  induction S generalizing N with
  | nil =>
    have e : N.arcs = ∅ := m.2.2
    exact fun _ => notMem_empty _ (e ▸ show (r,x) ∈ N.arcs from f)
  | cons p S ih =>
    intro eq
    have ne := (m.no_first h t List.mem_cons_self).trans_eq eq
    obtain ⟨_,k⟩ := m.first
    obtain ⟨a,b⟩ := k.leaf_parent h q f l ne
    exact ih (h.pick p) a b (k.keep h l ne.symm) (m.tail h) t.2 eq

lemma lock_below (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (z : Locked B x) (w : y ∈ H.leaves) : Locked (B.fill x H) y := by
  refine ⟨by rw [l.leaves];exact mem_union_right _ w,?_⟩
  intro S m tc eq
  obtain ⟨I,O,f⟩ := l.factor b h m
  obtain ⟨i,o⟩ := f.rows b h
  have t := z.2 O o (f.tc b h l tc).2
  have a := disjoint_left.mp l.sep (mem_erase.mpr ⟨t,o.winner b⟩)
  have ne : wins B O ≠ wins H I := fun k => a (k.symm ▸ i.winner h)
  rw [(f.full b h l).2,Equiv.swap_apply_of_ne_of_ne t ne] at eq
  exact a (eq.symm ▸ w)

lemma lowest_lock (b : N.Binary) (t : N.reticulations ≠ ∅) : ∃ y, Locked N y := by
  obtain ⟨r,q,min⟩ := b.clean.farthest (ne_empty_iff_nonempty.mp t)
  obtain ⟨v,a⟩ := out_one.mp (ret_degree b q)
  have e := (children_unique.mp a _).mpr rfl
  by_cases y : v ∈ N.leaves
  · exact ⟨v,hybrid_leaf_lock b q e y⟩
  have cut : Bridge N (r,v) := by
    apply single_bridge b e
    intro u p
    have no : u ∉ N.reticulations := fun k => min _ k (e.path.trans_left p)
    rcases p.cases_tail with eq|⟨w,_,f⟩
    · subst u;exact (binary_child b e).resolve_right no
    exact (binary_child b f).resolve_right no
  have g := (bridge_iff b e).mp cut
  have bb := g.crown_binary b e
  have hb := g.branch_binary b e y
  have l := g.link b.clean e
  have f := crown_edge.mpr ⟨e,b.clean.no_back e⟩
  have z : r ∈ (N.crown v).reticulations :=
    mem_ret.mpr ⟨f.left,(crown_in (b.clean.no_back e)).trans (mem_ret.mp q).2⟩
  obtain ⟨w,p⟩ := hb.clean.leaves
  have lock := lock_below l bb hb (hybrid_leaf_lock bb z f l.hole) p
  rw [branch_fill] at lock
  exact ⟨_,lock⟩

lemma accept_tip (q : Family) (x : ℕ) : q.accept (tip x) := by
  cases q with
  | all => trivial
  | orchard => exact ⟨_,minimal_empty (tip_binary x) rfl⟩
  | treeChild =>
    refine ⟨tip_binary x,fun v hv n => ?_⟩
    rw [tip_nodes,mem_singleton] at hv
    exact (n (by rw [hv];rfl)).elim

namespace Proof

/-- A singleton that cannot share the survivor of any tree-child row (`thm:survival`). -/
theorem tcs_survival_obstruction (N : Network) (b : N.Binary) (t : N.reticulations ≠ ∅) :
    ∃ y ∈ N.leaves, ∀ S, MinimalReduction N S → TreeChildSequence S →
      ¬Reduced N ⟨y,∅⟩ S true := by
  obtain ⟨y,l,h⟩ := lowest_lock b t
  exact ⟨y,l,fun S m tc r => h S m tc ((reduced_tip true).mp r rfl)⟩

/-- Survival under the tree-child rule at arbitrary level (`thm:survival`). -/
theorem tcs_survival (N : Network) (b : N.Binary) (q : Family) :
    (∃ F, N.Covers q F true true) ↔ N.Tree := by
  constructor
  · rintro ⟨F,k⟩
    refine ⟨b,by_contra fun ne => ?_⟩
    obtain ⟨y,l,t⟩ := tcs_survival_obstruction N b ne
    obtain ⟨S,hs,r⟩ := k.2 _ ((b.singleton l).sub b) (accept_tip q y)
    exact t _ (k.1 S hs).1 ((k.1 S hs).2 rfl) r
  intro tree
  apply (unrestricted_finite N b q true true).mpr
  intro M hm
  have d := (mem_outputs b).mp (mem_filter.mp hm).1
  have level : LevelOne N := one_hybrid_level b (by simp [tree.2])
  obtain ⟨S,m,r⟩ := short_common level (tree_short tree) M d
  exact ⟨_,mem_candidates.mpr ⟨m,fun _ => tree.tc m⟩,r⟩

/-- Equality of the survival minima on the finite domain (`thm:survival`). -/
theorem tcs_survival_value (N : Network) (b : N.Binary) (k : ℕ) :
    Optimal N true true k ↔ N.Tree ∧ Optimal N true false k := by
  have same (h : N.Tree) (F) : Cover N F true true ↔ Cover N F true false :=
    ⟨fun c => ⟨fun S m => ⟨(c.1 S m).1,by simp⟩,c.2⟩,
      fun c => ⟨fun S m => ⟨(c.1 S m).1,fun _ => h.tc (c.1 S m).1⟩,c.2⟩⟩
  constructor
  · intro h
    obtain ⟨F,a,_⟩ := h.1
    have t := (tcs_survival N b .all).mp ⟨F,(covers_all _ _ _ _).mpr a⟩
    exact ⟨t,by simpa only [Optimal,same t] using h⟩
  rintro ⟨t,h⟩
  simpa only [Optimal,same t] using h

end Proof

end
end ReticulateTargets
