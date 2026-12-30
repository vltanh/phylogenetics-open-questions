module

public import ReticulateTargets.Splice

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P : Network} {u v w x y z : ℕ}

lemma Binary.stable (h : N.Binary) : N.Stable := by
  intro x y hxy
  have ho : N.outDegree x = 1 := out_one.mpr ⟨y,hxy.out⟩
  rcases hxy.incoming with e|e
  · subst x
    have := h.root_degree
    omega
  exact h.no_unary x ⟨e,ho⟩

lemma Stable.eq (h : N.Stable) (k : N.Moves M) : N = M := by
  rcases k.cases_head with e|⟨P,⟨_,x,y,hxy,_⟩,_⟩
  · exact e
  exact (h x y hxy).elim

lemma Moves.unique (a : N.Moves M) (b : N.Moves P) (hm : M.Stable)
    (hp : P.Stable) : M = P := by
  obtain ⟨_,em,ep⟩ := Moves.join a b
  exact (hm.eq em).trans (hp.eq ep).symm

lemma splice_root (h : N.Clean) (ho : N.children N.root = {y}) :
    N.splice N.root y = ⟨y,N.arcs.erase (N.root,y)⟩ := by
  apply edge_ext (by simp [splice, remap])
  intro u v
  have hx : N.Can N.root y := ⟨ho,.inl rfl⟩
  rw [splice_edge' (h.ne hx.edge)]
  change _ ↔ (u,v) ∈ _
  simp only [mem_erase, h.root, false_and, or_false]
  have h₁ : u = N.root → N.E u v → v = y := fun e hv => hx.only (e ▸ hv)
  have h₂ := h.root u
  change _ ↔ _ ∧ N.E u v
  grind

lemma splice_other (h : N.Clean) (hi : N.parents x = {u}) (ho : N.children x = {y}) :
    N.splice x y = ⟨N.root,insert (u,y) ((N.arcs.erase (u,x)).erase (x,y))⟩ := by
  have hin := parents_unique.mp hi
  have he := (hin u).mpr rfl
  have hne : N.root ≠ x := by rintro heq; exact h.root _ (heq.symm ▸ he)
  apply edge_ext (by simp [splice,remap,hne])
  intro a b
  have hx : N.Can x y := ⟨ho,.inr (in_one.mpr ⟨_,hi⟩)⟩
  rw [splice_edge' (h.ne hx.edge), hin]
  change _ ↔ (a,b) ∈ insert _ ((N.arcs.erase _).erase _)
  simp only [mem_insert, mem_erase, Prod.mk.injEq]
  have h₁ : a = x → N.E a b → b = y := fun e hv => hx.only (e ▸ hv)
  have h₂ : b = x → N.E a b → a = u := fun e hv => (hin a).mp (e ▸ hv)
  have h₃ := h.ne he
  have h₄ := h.ne hx.edge
  change _ ↔ _ ∨ _ ∧ _ ∧ N.E a b
  grind

lemma suppress_choice (k : ℕ) (h : N.Rooted) :
    (∃ M, N.Step M ∧ suppress (k+1) N = suppress k M) ∨
    N.Stable ∧ suppress (k+1) N = N := by
  rw [suppress]
  split
  · rename_i v hv
    have ho := toList_eq_singleton_iff.mp hv
    have hc : N.Can N.root v := ⟨ho,.inl rfl⟩
    exact .inl ⟨_,hc.step h,by rw [splice_root h.toClean ho]⟩
  rename_i hroot
  split
  · rename_i emp
    refine .inr ⟨?_,rfl⟩
    intro x y hc
    rcases hc.incoming with hx|hx
    · subst x
      exact hroot y (toList_eq_singleton_iff.mpr hc.out)
    have hv : x ∈ N.nodes.filter (fun v => N.inDegree v = 1 ∧ N.outDegree v = 1) :=
      mem_filter.mpr ⟨hc.edge.left,
      ⟨hx,out_one.mpr ⟨_,hc.out⟩⟩⟩
    rw [toList_eq_nil.mp emp] at hv
    exact notMem_empty _ hv
  rename_i x tail list
  have hm : x ∈ (N.nodes.filter fun v => N.inDegree v = 1 ∧ N.outDegree v = 1).toList := by
    rw [list]; simp
  obtain ⟨hi,ho⟩ := (mem_filter.mp (mem_toList.mp hm)).2
  obtain ⟨u,hu⟩ := in_one.mp hi
  obtain ⟨w,hw⟩ := out_one.mp ho
  have hc : N.Can x w := ⟨hw,.inr hi⟩
  refine .inl ⟨_,hc.step h,?_⟩
  rw [splice_other h.toClean hu hw]
  simp [hu,hw]

lemma normalize {k : ℕ} (h : N.Rooted) (hk : N.nodes.card ≤ k) :
    N.Moves (suppress k N) ∧ (suppress k N).Stable := by
  induction k generalizing N with
  | zero =>
    have := card_pos.mpr (show N.nodes.Nonempty from ⟨_,root_mem N⟩)
    omega
  | succ k ih =>
    rcases suppress_choice k h with ⟨M,hs,he⟩|⟨hn,he⟩
    · rw [he]
      have := hs.lt
      obtain ⟨hm,hg⟩ := ih hs.target (by omega)
      exact ⟨.head hs hm,hg⟩
    rw [he]
    exact ⟨.refl,hn⟩

lemma suppress_eq {k : ℕ} (h : N.Rooted) (hk : N.nodes.card ≤ k) (m : N.Moves M)
    (hf : M.Stable) : suppress k N = M :=
  Moves.unique (normalize h hk).1 m (normalize h hk).2 hf

end
end Network
end ReticulateTargets
