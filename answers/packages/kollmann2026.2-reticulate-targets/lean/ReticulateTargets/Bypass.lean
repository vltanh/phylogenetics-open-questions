module

public import ReticulateTargets.Targets

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}
variable {r : ℕ}

/-- The side survives in one branch leading to the hybrid. The other branch
enters the hybrid from outside the descendants of the side vertex. -/
structure Bypass (N : Network) (v a r b : ℕ) : Prop where
  leaves : N.leaves = {a,b}
  distinct : a ≠ b
  side : N.E v a
  lower : N.E r b
  ne : v ≠ r
  path : N.Reaches v r
  other : ∃ u, N.E u r ∧ ¬N.Reaches v u

namespace Bypass
variable (d : N.Bypass v a r b)
include d

lemma upper_leaf : a ∈ N.leaves := by simp [d.leaves]
lemma lower_leaf : b ∈ N.leaves := by simp [d.leaves]

lemma ret (h : N.Loose) : r ∈ N.reticulations := by
  obtain ⟨u,f,p⟩ := d.other
  rcases d.path.cases_tail with eq|⟨w,hp,g⟩
  · exact (d.ne eq.symm).elim
  have ne : u ≠ w := fun e => p (e.symm ▸ hp)
  have sub : ({u,w} : Finset ℕ) ⊆ N.parents r :=
    insert_subset (mem_parents.mpr f) (singleton_subset_iff.mpr (mem_parents.mpr g))
  have left : 2 ≤ N.inDegree r := by simpa [ne,inDegree] using card_le_card sub
  have right := (h.deg r f.right).2
  have := out_pos d.lower
  exact mem_ret.mpr ⟨f.right,by omega⟩

lemma fixed (h : N.Loose) (c : N.Can x y) : v ≠ x ∧ r ≠ x ∧ a ≠ x ∧ b ≠ x := by
  refine ⟨?_,?_,fun e => c.edge.not_leaf (e ▸ d.upper_leaf),
    fun e => c.edge.not_leaf (e ▸ d.lower_leaf)⟩
  · rintro rfl
    rcases d.path.cases_head with eq|⟨u,f,p⟩
    · exact d.ne eq
    have eq := (c.only f).trans (c.only d.side).symm
    subst u
    exact d.lower.not_leaf ((leaf_stop d.upper_leaf p) ▸ d.upper_leaf)
  rintro rfl
  have hi := (mem_ret.mp (d.ret h)).2
  rcases c.incoming with e|e
  · rw [e,indeg_zero.mpr h.root] at hi;contradiction
  omega

lemma splice (h : N.Loose) (c : N.Can x y) : (N.splice x y).Bypass v a r b := by
  obtain ⟨vx,rx,ax,bx⟩ := d.fixed h c
  have nx := h.toClean.ne c.edge
  refine ⟨(c.leaves h.toRooted).trans d.leaves,d.distinct,
    (splice_edge' nx).mpr ⟨vx,ax,Or.inl d.side⟩,
    (splice_edge' nx).mpr ⟨rx,bx,Or.inl d.lower⟩,d.ne,?_,?_⟩
  · simpa only [remap_ne vx,remap_ne rx] using c.reaches d.path
  have back {z} (q : (N.splice x y).Reaches v z) : N.Reaches v z := by
    by_cases eq : v = z
    · rw [eq]
    exact (c.path (strict_of_ne q eq)).to_reflTransGen
  obtain ⟨u,e,p⟩ := d.other
  by_cases eq : u = x
  · subst u
    have nr : x ≠ N.root := by
      intro rt
      have walk := h.conn _ d.side.left
      rw [← rt] at walk
      rcases walk.cases_head with eq|⟨w,f,q⟩
      · exact vx eq.symm
      have we := (c.only f).trans (c.only e).symm
      subst w
      exact h.acyc _ ((strict_of_ne d.path d.ne).trans_left q)
    obtain ⟨w,g⟩ := h.toRooted.parent c.edge.left nr
    exact ⟨w,(splice_edge' nx).mpr ⟨h.toClean.ne g,rx,Or.inr ⟨g,c.only e⟩⟩,
      fun q => p ((back q).tail g)⟩
  exact ⟨u,(splice_edge' nx).mpr ⟨eq,rx,Or.inl e⟩,fun q => p (back q)⟩

lemma moves (h : N.Loose) (m : N.Moves M) : M.Bypass v a r b := by
  induction m with
  | refl => exact d
  | tail t step ih =>
    obtain ⟨_,x,y,k,rfl⟩ := step
    exact ih.splice (Moves.loose t h) k
end Bypass

lemma full_switch (h : N.Binary) : N.PartialSwitching N.arcs := by
  refine ⟨Subset.rfl,fun _ e _ => e,?_⟩
  intro v hv
  obtain ⟨x,e⟩ := h.parent (mem_ret.mp hv).1 (ret_nonroot h hv)
  exact card_pos.mpr ⟨(x,v),mem_filter.mpr ⟨e,rfl⟩⟩

lemma traced_path {Y : Finset ℕ} (p : N.Reaches x y) (k : N.Reaches y z) (hz : z ∈ Y) :
    (N.traced N.arcs Y).Reaches x y := by
  induction p with
  | refl => exact .refl
  | tail _ f ih =>
    exact (ih (.head f k)).tail (traced_edge.mpr ⟨f,z,hz,k⟩)

lemma Gall.bypass (g : N.Gall r) (hv : v ∈ N.nodes) (hn : v ∉ N.leaves) (ne : v ≠ N.root)
    (nr : v ≠ r) (f : N.E v a) (e : N.E r b) (l : a ∈ N.leaves) :
    ∃ T, N.Display T ∧ T.Bypass v a r b := by
  have lb := g.below e
  have diff : a ≠ b := fun eq => nr
    ((parents_unique.mp (e.leaf_column g.binary lb) _).mp (eq ▸ f))
  have sub := insert_subset l (singleton_subset_iff.mpr lb)
  have ⟨tp,tl⟩ := traced_part g.binary (full_switch g.binary) sub (insert_nonempty _ _)
  obtain ⟨u,k,ou⟩ := g.outsider hv hn ne
  have d : (N.traced N.arcs {a,b}).Bypass v a r b := by
    refine ⟨tl,diff,traced_edge.mpr ⟨f,a,by simp,.refl⟩,
      traced_edge.mpr ⟨e,b,by simp,.refl⟩,nr,traced_path (g.flow hv hn) e.desc (by simp),
      u,traced_edge.mpr ⟨k,b,by simp,e.desc⟩,fun p => ou ?_⟩
    exact ReflTransGen.mono (show (N.traced N.arcs {a,b}).E ≤ N.E from
      fun _ _ => tp.below.edge) _ _ p
  obtain ⟨m,s⟩ := normalize tp.reach (le_refl _)
  exact ⟨_,⟨s,_,tp,m⟩,d.moves (tp.loose g.binary) m⟩

end
end Network
end ReticulateTargets
