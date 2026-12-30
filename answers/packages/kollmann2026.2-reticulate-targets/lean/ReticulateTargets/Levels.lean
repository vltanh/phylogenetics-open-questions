module

public import ReticulateTargets.Separated

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}

lemma cycle_ren (σ : Perm) (he : (x,y) ∈ cycleArcs N) :
    (σ x,σ y) ∈ cycleArcs (N.ren σ) := by
  obtain ⟨e,hb⟩ := mem_cycle.mp he
  have t : TransGen (undirected (N.arcs.erase (x,y))) x y :=
    by_contra fun f => hb ⟨e,f⟩
  have map {u v} (f : (u,v) ∈ N.arcs.erase (x,y)) :
      (σ u,σ v) ∈ (N.ren σ).arcs.erase (σ x,σ y) := by
    obtain ⟨ne,ef⟩ := mem_erase.mp f
    exact mem_erase.mpr ⟨fun eq => ne (Prod.ext (σ.injective (congrArg Prod.fst eq))
      (σ.injective (congrArg Prod.snd eq))), (ren_edge σ).mpr ef⟩
  refine mem_cycle.mpr ⟨(ren_edge σ).mpr e,fun b => b.2 ?_⟩
  exact ren_tg σ (fun _ _ h => h.imp (fun f => map f) (fun f => map f)) t

lemma level_ren (σ : Perm) (h : LevelOne N) : LevelOne (N.ren σ) := by
  refine ⟨h.1.ren σ,?_⟩
  intro a ha b hb ne p
  have g : TransGen (undirected (cycleArcs ((N.ren σ).ren σ.symm))) (σ.symm a) (σ.symm b) :=
    ren_tg σ.symm (fun _ _ t => t.imp (fun e => cycle_ren _ e) (fun e => cycle_ren _ e)) p
  rw [ren_symm] at g
  apply h.2 _ ?_ _ ?_ (σ.symm.injective.ne ne) g
  · simpa using (ren_ret σ.symm).mpr ha
  simpa using (ren_ret σ.symm).mpr hb

lemma Link.rebase (l : B.Link x H) :
    (B.ren (Equiv.swap x H.root)).Link H.root H ∧ B.fill x H =
      (B.ren (Equiv.swap x H.root)).fill H.root H := by
  have t : B.Link x (tip H.root) :=
    l.bottom_sub (by rw [tip_nodes,singleton_subset_iff];exact root_mem H)
  rw [← t.end_fill]
  constructor
  · constructor
    · rw [t.leaves,tip_leaves];simp
    intro u hu hv
    rw [t.nodes,mem_union,tip_nodes,mem_singleton] at hu
    exact hu.resolve_left fun e => l.above (mem_erase.mp e).2 (mem_erase.mp e).1 hv
  rw [fill_self_root]
  simp [fill,tip]

lemma Link.level (l : B.Link x H) (b : LevelOne B) (k : LevelOne H) :
    LevelOne (B.fill x H) := by
  obtain ⟨l',e⟩ := l.rebase
  rw [e,l'.level_iff (b.1.ren _) k.1]
  exact ⟨level_ren _ b,k⟩

lemma binary_child (h : N.Binary) (e : N.E x y) : N.inDegree y = 1 ∨ y ∈ N.reticulations := by
  have p := h.degree e.right (show y ≠ N.root from fun f => h.clean.root _ (f ▸ e))
  exact p.elim (fun t => Or.inl t.1) (fun t => Or.inr (mem_ret.mpr ⟨e.right,t.1⟩))

lemma level_tc (h : LevelOne N) : N.TreeChild := by
  refine ⟨h.1,?_⟩
  intro v hv ne
  by_contra! bad
  have all {w} (e : N.E v w) : w ∈ N.reticulations :=
    (binary_child h.1 e).resolve_left (bad w (mem_children.mpr e))
  by_cases c : N.outDegree v = 2
  · obtain ⟨u,w,neq,he⟩ := out_two.mp c
    have f : N.E v u := mem_children.mp (by rw [he];simp)
    have g : N.E v w := mem_children.mp (by rw [he];simp)
    exact h.2 _ (all f) _ (all g) neq ((TransGen.single (Or.inr (ret_cycle h.1 f (all f)))
      : TransGen (undirected (cycleArcs N)) u v).tail (Or.inl (ret_cycle h.1 g (all g))))
  have r : v ∈ N.reticulations := mem_ret.mpr ⟨hv,by have := h.1.degrees hv;omega⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < N.outDegree v by omega)
  have e := mem_children.mp hw
  exact h.2 _ r _ (all e) (h.1.clean.ne e) (.single (Or.inl (ret_cycle h.1 e (all e))))

lemma one_hybrid_level (h : N.Binary)
    (p : ∀ x ∈ N.reticulations, ∀ y ∈ N.reticulations, x = y) :
    LevelOne N := ⟨h,fun x hx y hy ne => (ne (p x hx y hy)).elim⟩

def Good (N : Network) : Prop := N.reticulations = ∅ ∨ RootTriangleOnly N

lemma Link.good (l : B.Link H.root H) (b : B.Binary) (k : H.Binary) (m : B.arcs ≠ ∅) :
    (B.fill H.root H).Good ↔ B.Good ∧ H.reticulations = ∅ := by
  have hr : B.root ≠ H.root := fun e => m (congrArg arcs
    (tip_of_root b.rooted (e.symm ▸ l.hole)))
  have eq := l.ret b k
  rw [fill_self_root] at eq ⊢
  simp only [Good,RootTriangleOnly,eq,union_eq_empty,mem_union]
  constructor
  · rintro (⟨be,ke⟩|⟨a,v,h,h₁,h₂,h₃⟩)
    · exact ⟨Or.inl be,ke⟩
    have f : B.E B.root a := h₁.resolve_right fun e => l.above (root_mem _) hr (E.left e)
    have g : B.E B.root v := h₂.resolve_right fun e => l.above (root_mem _) hr (E.left e)
    have ke : H.reticulations = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      have t := mem_union_right B.reticulations hw
      rw [h,mem_singleton] at t
      subst w
      have eu := l.apart _ g.right (mem_ret.mp hw).1
      have d := (mem_ret.mp hw).2
      rw [eu,k.1] at d
      contradiction
    rw [ke,union_empty] at h
    have l₃ : B.E a v := h₃.resolve_right (by
      intro he
      have ext := l.apart _ g.right (E.right he)
      have d := (mem_ret.mp (show v ∈ B.reticulations by rw [h];simp)).2
      have := b.loose.leaf _ l.hole
      rw [ext] at d
      omega)
    exact ⟨Or.inr ⟨a,v,h,f,g,l₃⟩,ke⟩
  rintro ⟨be|⟨a,v,h,h₁,h₂,h₃⟩,ke⟩
  · exact Or.inl ⟨be,ke⟩
  exact Or.inr ⟨a,v,by rw [ke,union_empty,h],Or.inl h₁,Or.inl h₂,Or.inl h₃⟩

end
end Network
end ReticulateTargets
