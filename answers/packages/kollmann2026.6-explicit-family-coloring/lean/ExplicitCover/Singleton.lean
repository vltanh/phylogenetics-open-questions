module

public import ExplicitCover.Normal

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

variable {G H P Q B M N : Network} {r x y z : ℕ} {p : Pair} {S : List Pair}
variable {T U V : ExplicitCover.Tree} {A : Finset ℕ}

lemma empty_from_leaf (he : N.arcs = ∅) (m : x ∈ N.leaves) : N = tip x :=
  ext (empty_root he m) he

lemma E.not_leaf (f : N.E x y) : x ∉ N.leaves :=
  fun l => outdeg_zero.mp (mem_leaf.mp l).2 _ f

lemma E.nonroot (f : N.E x y) (h : N.Clean) : y ≠ N.root :=
  fun eq => h.root _ (eq ▸ f)

lemma ret_nonroot (h : N.Binary) (r : x ∈ N.reticulations) : x ≠ N.root := by
  intro eq
  have hi := (mem_ret.mp r).2
  rw [eq,h.1] at hi;contradiction

lemma binary_child (h : N.Binary) (e : N.E x y) : N.inDegree y = 1 ∨ y ∈ N.reticulations := by
  have p := h.degree e.right (show y ≠ N.root from fun f => h.clean.root _ (f ▸ e))
  exact p.elim (fun t => Or.inl t.1) (fun t => Or.inr (mem_ret.mpr ⟨e.right,t.1⟩))

lemma Clean.farthest (h : N.Clean) {A : Finset ℕ} (a : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ A, ¬N.Before x y := by
  let down (x : ℕ) := A.filter fun y => N.Before x y
  obtain ⟨v,hv,min⟩ := exists_min_image A (fun v => (down v).card) a
  refine ⟨v,hv,?_⟩
  intro w hw f
  have sub : down w ⊂ down v := by
    refine ⟨fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,f.trans (mem_filter.mp ht).2⟩,?_⟩
    exact fun g => h.acyc w (mem_filter.mp (g (mem_filter.mpr ⟨hw,f⟩))).2
  exact (card_lt_card sub).not_ge (min w hw)

lemma Binary.bottom (h : N.Binary) (ne : N.arcs ≠ ∅) :
    ∃ x, x ∈ N.nodes ∧ x ∉ N.leaves ∧ ∀ y, N.E x y → y ∈ N.leaves := by
  obtain ⟨⟨u,v⟩,f⟩ := ne_empty_iff_nonempty.mp ne
  have e : N.E u v := f
  obtain ⟨w,hw,p⟩ := h.clean.farthest (A := N.nodes \ N.leaves)
    ⟨u,mem_sdiff.mpr ⟨e.left,e.not_leaf⟩⟩
  exact ⟨_,(mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2,fun y t => by
    by_contra hy
    exact p y (mem_sdiff.mpr ⟨t.right,hy⟩) t.path⟩

lemma Binary.any_tree (h : N.Binary) {Y : Finset ℕ} (d : Y ⊆ N.leaves) (n : Y.Nonempty) :
    ∃ T, N.Display T ∧ T.leaves = Y ∧ T.reticulations = ∅ := by
  have pre : ∀ y, ∃ x, y ∈ N.nodes → y ≠ N.root → N.E x y := by
    intro y
    by_cases c : y ∈ N.nodes ∧ y ≠ N.root
    · obtain ⟨x,hx⟩ := h.parent c.1 c.2
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨0,fun hy ne => (c ⟨hy,ne⟩).elim⟩
  choose f hf using pre
  let A := N.arcs.filter fun e => e.1 = f e.2
  have ha : N.PartialSwitching A := by
    refine ⟨filter_subset _ _,?_,?_⟩
    · rintro ⟨x,y⟩ he nc
      have e : N.E x y := he
      have in1 := (binary_child h e).resolve_right nc
      have g := hf _ e.right (e.nonroot h.clean)
      exact mem_filter.mpr ⟨he,(parents_unique.mp (parent_of_one in1 g) x).mp e⟩
    intro y hr
    exact card_pos.mpr ⟨(f y,y),mem_filter.mpr ⟨mem_filter.mpr
      ⟨hf _ (mem_ret.mp hr).1 (ret_nonroot h hr),rfl⟩,rfl⟩⟩
  obtain ⟨q,l⟩ := display_prune h ha d n
  refine ⟨_,q,l,eq_empty_of_forall_notMem ?_⟩
  have tp := (traced_part h ha d n).1
  have mv : (N.traced A Y).Moves (N.prune A Y) :=
    (normalize (tp.loose h).toRooted (card_le_card tp.below.nodes)).1
  intro z hz
  have hc := (mem_ret.mp (mv.ret_subset (tp.loose h) hz)).2
  have le : ((N.traced A Y).parents z).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    exact (mem_filter.mp (traced_edge.mp (mem_parents.mp hu)).1).2.trans
      (mem_filter.mp (traced_edge.mp (mem_parents.mp hv)).1).2.symm
  unfold inDegree at hc
  omega
lemma Tree.fork (t : N.Tree) (hx : x ∈ N.nodes) (n : x ∉ N.leaves) :
    N.outDegree x = 2 := by
  have ne : N.outDegree x ≠ 0 := fun e => n (mem_leaf.mpr ⟨hx,e⟩)
  have r : N.inDegree x ≠ 2 := fun d =>
    notMem_empty _ (t.2 ▸ show x ∈ N.reticulations from mem_ret.mpr ⟨hx,d⟩)
  have := t.1.degrees hx
  omega

lemma Tree.bottom (t : N.Tree) (ne : N.arcs ≠ ∅) :
    ∃ v a b, a ≠ b ∧ N.E v a ∧ N.E v b ∧ a ∈ N.leaves ∧ b ∈ N.leaves := by
  obtain ⟨x,hx,n,f⟩ := t.1.bottom ne
  obtain ⟨u,w,g,p⟩ := out_two.mp (t.fork hx n)
  have a : N.E x u := mem_children.mp (by simp [p])
  have b : N.E x w := mem_children.mp (by simp [p])
  exact ⟨_,_,_,g,a,b,f _ a,f _ b⟩

lemma Tree.distinct (t : N.Tree) (ne : N.arcs ≠ ∅) :
    ∃ a ∈ N.leaves, ∃ b ∈ N.leaves, a ≠ b := by
  obtain ⟨_,_,_,hne,_,_,a,b⟩ := t.bottom ne
  exact ⟨_,a,_,b,hne⟩

lemma Binary.singleton (h : N.Binary) (hl : x ∈ N.leaves) : N.Display (tip x) := by
  obtain ⟨T,d,l,r⟩ := h.any_tree (singleton_subset_iff.mpr hl) (singleton_nonempty x)
  have a : T.Tree := ⟨d.binary h,r⟩
  have he : T.arcs = ∅ := by
    by_contra c
    obtain ⟨u,hu,v,hv,n⟩ := a.distinct c
    rw [l,mem_singleton] at hu hv
    exact n (hu.trans hv.symm)
  rwa [← empty_from_leaf he (show x ∈ T.leaves by simp [l])]


lemma Link.below_display (h : B.Link x H) (b : B.Binary) (g : H.Binary)
    (m : H.Display M) : (B.fill x H).Display M := by
  have z := h.build_display b g (b.singleton h.hole) m (mem_singleton_self _)
  rwa [fill_tip] at z

end
end Network
end Raw

end ExplicitCover
