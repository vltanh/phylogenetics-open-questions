module

public import NearStack.RecTest

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

lemma sweep (hN : N.Normal) (ha : N.Switching A) (i : N.inDegree q = 1)
    (clear : ¬ N.ReticChild q) (all : ∀ w ∈ N.visible q, R A v w) : R A v q := by
  have qn := indegree_node i
  by_cases hz : N.outDegree q = 0
  · exact all q ((visible_iff hN (mem_filter.mpr ⟨qn,hz⟩) qn).mpr fun _ _ => .refl)
  obtain ⟨⟨q₁,x⟩,e⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨ex,rfl : q₁ = q⟩ := mem_filter.mp e
  have nr : q₁ ∉ N.retics := fun t => by have := (mem_filter.mp t).2; omega
  obtain ⟨y,ey,ne⟩ := second_child (show rel N.arcs q₁ x from ex) (tree_out hN ex nr)
  have ix := no_retic_one hN clear ex
  have iy := no_retic_one hN clear ey
  obtain ⟨a,ax⟩ := visible_nonempty hN (head_node ex)
  obtain ⟨b,by'⟩ := visible_nonempty hN (head_node ey)
  exact split_lca hN ha (switch_keep ha ex ix) (switch_keep ha ey iy) ne.symm
    (visible_switch hN ha ax) (visible_switch hN ha by')
    (all a (child_visible hN ex ix ax)) (all b (child_visible hN ey iy by'))

namespace Genuine
variable (k : Fork N a b p r g) (hN : N.Normal)
include k hN

lemma all (hy : y ∈ N.leaves) (ya : y ≠ a) (yb : y ≠ b) : Pair N a b y := by
  exact cluster_at hN (tail_node k.pa) (.single k.pa)
    ((ReflTransGen.single k.pr).tail k.rb)
    (fun h => (k.below_p hN h hy).elim ya yb) hy

lemma not_r (hx : x ∈ N.leaves) (xb : x ≠ b) : ¬ R N.arcs r x :=
  fun t => xb (k.only_b hN t (retic_not_leaf hN k.ret hx))

lemma replace_out (e : rel N.arcs u r) (hz : z ∈ N.visible u)
    (hx : x ∈ N.leaves) (hy : y ∈ N.leaves) (xb : x ≠ b) (yb : y ≠ b)
    (h : Pair N x y z) : Pair N x y b := by
  obtain ⟨A,ha,v,vx,vy,vz⟩ := h
  obtain ⟨B,hB,er,ch⟩ := switch_at hN ha e
  have vx' := k.preserve hN ha ch vx hx xb
  refine ⟨B,hB,v,vx',k.preserve hN ha ch vy hy yb,?_⟩
  intro vb
  have vu := k.back hN hB er vb vx' hx xb
  have vz' := vu.trans (visible_switch hN hB hz)
  have zb : z ≠ b := by
    intro h
    subst z
    rcases binary_parents (mem_filter.mp k.ret).2 k.pr k.gr k.sep e with f|f
    · exact (Pivot.outside ⟨k.ret,k.pr,k.gr,k.sep⟩ hN (f ▸ hz)) (.single k.rb)
    exact k.b_out hN (f ▸ hz)
  exact vz (k.preserve hN hB (Change.rev ch) vz' (vis_leaf hN hz) zb)

lemma insert_b (e : rel N.arcs u r) (hx : x ∈ N.leaves) (hy : y ∈ N.leaves)
    (xb : x ≠ b) (yb : y ≠ b) (ha : N.Switching A) (vu : R A v u)
    (vx : R A v x) (vy : ¬ R A v y) : Pair N b x y := by
  obtain ⟨B,hB,er,ch⟩ := switch_at hN ha e
  have nu : ¬ R N.arcs r u := no_cycle hN e
  exact ⟨B,hB,v,(((Change.fixed ch ha hB _ _ nu).mp vu).tail er).tail (k.leaf_b hN hB),
    k.preserve hN ha ch vx hx xb,
    fun t => vy (k.preserve hN hB (Change.rev ch) t hy yb)⟩

lemma moveA (hx : x ∈ N.leaves) (hy : y ∈ N.leaves) (xb : x ≠ b) (yb : y ≠ b)
    (t : Pair N a x y) : Pair N b x y := by
  by_cases he : x = a
  · subst x
    exact (all k hN hy t.diff.symm yb).swap
  obtain ⟨A,ha,v,va,vx,vy⟩ := t
  have vp := leaf_alone hN ha k.left (k.leaf_a hN ha) va vx he
  exact insert_b k hN k.pr hx hy xb yb ha vp vx vy

lemma pullC (hc : c ∈ N.visible g) (hx : x ∈ N.leaves) (xb : x ≠ b)
    (h : Pair N b x a) : Pair N c x b := by
  obtain ⟨A,ha,v,vb,vx,va⟩ := h
  have e : rel A g r := (k.choose hN ha).resolve_left
    (fun f => va ((k.back hN ha f vb vx hx xb).tail (k.leaf_a hN ha)))
  have vc := (k.back hN ha e vb vx hx xb).trans (visible_switch hN ha hc)
  obtain ⟨B,hB,er,ch⟩ := switch_at hN ha k.pr
  have vx' := k.preserve hN ha ch vx hx xb
  refine ⟨B,hB,v,k.preserve hN ha ch vc (vis_leaf hN hc)
    (fun h => k.b_out hN (h ▸ hc)),vx',?_⟩
  intro vb'
  have va' := (k.back hN hB er vb' vx' hx xb).tail (k.leaf_a hN hB)
  exact va (k.preserve hN hB (Change.rev ch) va' k.left k.ne)

end Genuine

end Recognition
end NearStackProof
