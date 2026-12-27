module

public import ReticulateTargets.Levels

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}

lemma E.not_leaf (f : N.E x y) : x ∉ N.leaves :=
  fun l => outdeg_zero.mp (mem_leaf.mp l).2 _ f

lemma E.nonroot (f : N.E x y) (h : N.Clean) : y ≠ N.root :=
  fun eq => h.root _ (eq ▸ f)

lemma E.leaf_column (e : N.E x y) (h : N.Binary) (hy : y ∈ N.leaves) : N.parents y = {x} :=
  parent_of_one (h.one_leaf_parent hy (e.nonroot h.clean)) e

lemma E.desc (f : N.E x y) : N.Reaches x y := .single f

lemma leaf_stop (l : x ∈ N.leaves) (p : N.Reaches x y) : x = y := by
  rcases p.cases_head with eq|⟨_,e,_⟩
  · exact eq
  exact (e.not_leaf l).elim

lemma leaf_not_ret (h : N.Binary) (l : x ∈ N.leaves) : x ∉ N.reticulations := by
  intro r
  have := (mem_ret.mp r).2
  have := h.loose.leaf _ l
  omega

lemma ret_degree (h : N.Binary) (r : x ∈ N.reticulations) : N.outDegree x = 1 := by
  have hp := h.degrees (mem_ret.mp r).1
  have := (mem_ret.mp r).2
  omega

lemma ret_nonroot (h : N.Binary) (r : x ∈ N.reticulations) : x ≠ N.root := by
  intro eq
  have hi := (mem_ret.mp r).2
  rw [eq,h.1] at hi;contradiction

lemma branch_degree (h : N.Binary) (f : N.E x y) (r : x ∉ N.reticulations) :
    N.outDegree x = 2 := by
  have n := out_pos f
  have := h.degrees f.left
  have m : N.inDegree x ≠ 2 := fun e => r (mem_ret.mpr ⟨f.left,e⟩)
  omega

lemma pair_children (h : N.Binary) (f : N.E x y) (g : N.E x z) (ne : y ≠ z) :
    N.children x = {y,z} := by
  apply Eq.symm
  refine eq_of_subset_of_card_le (insert_subset (mem_children.mpr f)
    (singleton_subset_iff.mpr (mem_children.mpr g))) ?_
  simpa [ne] using (show (N.children x).card ≤ 2 from (h.loose.deg _ f.left).1)

lemma card_children (A : Finset Arc) (x : ℕ) : (A.filter fun e => e.1 = x).card =
    ((A.filter fun e => e.1 = x).image Prod.snd).card := by
  symm
  refine card_image_of_injOn ?_
  intro u hu v hv eq
  exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) eq

lemma other_child (d : N.outDegree x = 2) (_f : N.E x y) :
    ∃ z, y ≠ z ∧ N.E x z := by
  obtain ⟨a,b,k,l⟩ := out_two.mp d
  by_cases eq : y = a
  · subst a
    exact ⟨b,k,mem_children.mp (by simp [l])⟩
  exact ⟨a,eq,mem_children.mp (by simp [l])⟩

lemma other_parent (d : N.inDegree x = 2) (_f : N.E y x) :
    ∃ z, y ≠ z ∧ N.E z x := by
  obtain ⟨a,b,k,l⟩ := in_two.mp d
  by_cases eq : y = a
  · subst a
    exact ⟨b,k,mem_parents.mp (by simp [l])⟩
  exact ⟨a,eq,mem_parents.mp (by simp [l])⟩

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

end
end Network
end ReticulateTargets
