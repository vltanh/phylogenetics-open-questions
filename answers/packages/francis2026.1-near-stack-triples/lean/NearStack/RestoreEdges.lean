module

public import NearStack.RestoreCore

set_option autoImplicit false

@[expose] public section

namespace NearStackProof

open NearStack Finset Relation

namespace Restore

variable {N M D E : Network} {f F : ℤ → ℤ} {a b c p q r g u v : ℤ}

variable {p' g' r' c' : ℤ}

lemma leaf_parent (hN : N.Normal) (h : a ∈ N.leaves) (e : rel N.arcs p a)
    (k : rel N.arcs u a) : u = p :=
  parent_eq (leaf_in hN h (head_nonroot hN e)) k e

lemma ordinary_nodes (h : Ordinary N a b p) (hd : Trim N D {p,b} b) :
    N.nodes = insert p (insert b D.nodes) ∧ p ∉ insert b D.nodes ∧ b ∉ D.nodes := by
  have ne : p ≠ b := by
    intro e
    exact no_leaf_edge h.lb (e ▸ h.pb : rel N.arcs b b)
  have hp := tail_node h.pa
  have hb := head_node h.pb
  rw [hd.nodes]
  refine ⟨?_,by simp [ne],by simp⟩
  ext x
  simp only [mem_insert,mem_sdiff,mem_singleton]
  grind

lemma ordinary_arcs (hN : N.Normal) (h : Ordinary N a b p) (hd : Trim N D {p,b} b)
    (x y : ℤ) : rel N.arcs x y ↔
      (rel D.arcs x y ∧ y ≠ a) ∨ (rel D.arcs x a ∧ y = p) ∨ (x = p ∧ (y = a ∨ y = b)) := by
  have h₁ : p ≠ a := by rintro rfl; exact no_leaf_edge h.la h.pa
  have h₂ : p ≠ b := by rintro rfl; exact no_leaf_edge h.lb h.pb
  have h₃ := h.ne
  have hp : N.outDegree p = 2 := by
    by_cases e : p = N.root
    · rcases hN.2.1 with k|k
      · exact e ▸ k
      have ha := head_node h.pa
      rw [k,mem_singleton] at ha
      exact False.elim (h₁ (e.trans ha.symm))
    have hh := hN.2.2.2.1 _ (tail_node h.pa) e
    have ho := out_pos h.pa
    have hne : N.outDegree p ≠ 1 := by
      intro he
      obtain ⟨z,hz⟩ := card_eq_one.mp he
      have ea : (p,a) ∈ N.arcs.filter (fun e => e.1 = p) := mem_filter.mpr ⟨h.pa,rfl⟩
      have eb : (p,b) ∈ N.arcs.filter (fun e => e.1 = p) := mem_filter.mpr ⟨h.pb,rfl⟩
      rw [hz,mem_singleton] at ea eb
      exact h₃ (congrArg Prod.snd (ea.trans eb.symm))
    omega
  have aux (v : ℤ) (hv : rel N.arcs p v) := binary_children hp h.pa h.pb h₃ hv
  have la (u : ℤ) (hu : rel N.arcs u a) := leaf_parent hN h.la h.pa hu
  have lb (u : ℤ) (hu : rel N.arcs u b) := leaf_parent hN h.lb h.pb hu
  have nb (u : ℤ) (hu : rel N.arcs b u) := no_leaf_edge h.lb hu
  have pa := h.pa
  have pb := h.pb
  simp only [hd.edges,mem_insert,mem_singleton]
  grind

lemma fork_nodes (h : CutFork N a b p g r c) (hd : Trim N D {p,g,r,b} b) :
    N.nodes = insert p (insert g (insert r (insert b D.nodes))) ∧
      p ∉ insert g (insert r (insert b D.nodes)) ∧ g ∉ insert r (insert b D.nodes) ∧
      r ∉ insert b D.nodes ∧ b ∉ D.nodes := by
  have ne := h.distinct
  have hp := tail_node h.pa
  have hg := tail_node h.gc
  have hr := head_node h.gr
  have hb := head_node h.rb
  rw [hd.nodes]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext x
    simp only [mem_insert,mem_sdiff,mem_singleton]
    grind
  all_goals simp only [mem_insert,mem_sdiff,mem_singleton]; grind

lemma fork_arcs (hN : N.Normal) (h : CutFork N a b p g r c)
    (hd : Trim N D {p,g,r,b} b) (x y : ℤ) : rel N.arcs x y ↔
      (rel D.arcs x y ∧ y ≠ a ∧ y ≠ c) ∨ (rel D.arcs x a ∧ y = p) ∨
      (rel D.arcs x c ∧ y = g) ∨ (x = p ∧ (y = a ∨ y = r)) ∨
      (x = g ∧ (y = c ∨ y = r)) ∨ (x = r ∧ y = b) := by
  have ne := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at ne
  have op (v : ℤ) (hv : rel N.arcs p v) := binary_children h.op h.pa h.pr (by grind) hv
  have og (v : ℤ) (hv : rel N.arcs g v) := binary_children h.og h.gc h.gr (by grind) hv
  have ur (v : ℤ) (hv : rel N.arcs r v) : v = b := by
    obtain ⟨z,hz⟩ := card_eq_one.mp h.or'
    have ea : (r,v) ∈ N.arcs.filter (fun e => e.1 = r) := mem_filter.mpr ⟨hv,rfl⟩
    have eb : (r,b) ∈ N.arcs.filter (fun e => e.1 = r) := mem_filter.mpr ⟨h.rb,rfl⟩
    rw [hz,mem_singleton] at ea eb
    exact congrArg Prod.snd (ea.trans eb.symm)
  have la (u : ℤ) (hu : rel N.arcs u a) := leaf_parent hN h.la h.pa hu
  have lb (u : ℤ) (hu : rel N.arcs u b) := leaf_parent hN h.lb h.rb hu
  have lc (u : ℤ) (hu : rel N.arcs u c) := parent_eq h.ic hu h.gc
  have lr (u : ℤ) (hu : rel N.arcs u r) := binary_parents h.ir h.pr h.gr (by grind) hu
  have nb (u : ℤ) (hu : rel N.arcs b u) := no_leaf_edge h.lb hu
  have pa := h.pa
  have pr := h.pr
  have gc := h.gc
  have gr := h.gr
  have rb := h.rb
  simp only [hd.edges,mem_insert,mem_singleton]
  grind

end Restore
end NearStackProof
