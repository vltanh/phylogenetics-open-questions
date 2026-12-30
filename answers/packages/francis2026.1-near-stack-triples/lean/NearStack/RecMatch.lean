module

public import NearStack.RecCluster

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

def Block (A : Finset Arc) (a y c u : ℤ) :=
  ∃ v, R A v a ∧ R A v y ∧ ¬ R A v c ∧ ¬ R A v u

def Match (A : Finset Arc) (a c y u : ℤ) :=
  Block A a y c u ∧ Block A c u a y

lemma Block.flip (h : Block A a y c u) : Block A y a u c := by
  obtain ⟨v,ha,hy,hc,hu⟩ := h
  exact ⟨v,hy,ha,hu,hc⟩

lemma Block.group (hN : N.Normal) (ha : N.Switching A) (h : Block A a y c u)
    (hx : R A v a) (hk : R A v c ∨ R A v u) : R A v y := by
  obtain ⟨w,hw,hy,hc,hu⟩ := h
  rcases common_end hN ha hw hx with hf|hf
  · exact (hk.elim (fun h => hc (hf.trans h)) (fun h => hu (hf.trans h))).elim
  exact hf.trans hy

lemma binary_split (hN : N.Normal) (ha : N.Switching A)
    (hl : a ∈ N.leaves) (hr : c ∈ N.leaves) (hne : a ≠ c) :
    ∃ v i j, rel A v i ∧ rel A v j ∧ i ≠ j ∧ R A i a ∧ R A j c := by
  have f : ∀ v ∈ N.nodes, R A v a → R A v c →
      ∃ v i j, rel A v i ∧ rel A v j ∧ i ≠ j ∧ R A i a ∧ R A j c := by
    refine height_induction hN _ ?_
    intro v _ ih va vc
    obtain ⟨i,ei,hi⟩ := va.cases_head.resolve_left
      (fun h => hne (leaf_last hl (h ▸ reach_lift ha.1 vc)))
    obtain ⟨j,ej,hj⟩ := vc.cases_head.resolve_left
      (fun h => hne (leaf_last hr (h ▸ reach_lift ha.1 va)).symm)
    by_cases eq : i = j
    · exact ih i (ha.1 ei) hi (eq.symm ▸ hj)
    exact ⟨v,i,j,ei,ej,eq,hi,hj⟩
  exact f N.root (mem_insert_self _ _) (switch_root hN ha (mem_filter.mp hl).1)
    (switch_root hN ha (mem_filter.mp hr).1)

lemma choose_split (hN : N.Normal) (ha : N.Switching A)
    (ei : rel A v i) (ej : rel A v j) (hne : i ≠ j)
    (h : R A v y) (hy : y ∈ N.leaves) : R A i y ∨ R A j y := by
  obtain ⟨w,e,hw⟩ := h.cases_head.resolve_left (fun he => no_leaf_edge (he ▸ hy) (ha.1 ei))
  have hn : v ∉ N.retics := fun k => hne (child_eq (retic_out hN k) (ha.1 ei) (ha.1 ej))
  rcases binary_children (tree_out hN (ha.1 ei) hn) (ha.1 ei) (ha.1 ej) hne (ha.1 e) with g|g
  · exact Or.inl (g ▸ hw)
  exact Or.inr (g ▸ hw)

lemma split_away (hN : N.Normal) (ha : N.Switching A)
    (ei : rel A v i) (ej : rel A v j) (hne : i ≠ j)
    (hk : R A j y) : ¬ R A i y := by
  intro h
  rcases common_end hN ha h hk with k|k
  · exact incomparable_children hN ha ei ej hne k
  exact incomparable_children hN ha ej ei hne.symm k

lemma Four.matching (h : Four N a c y u) (hN : N.Normal) (ha : N.Switching A) :
    Match A a c y u ∨ Match A a c u y := by
  obtain ⟨v,i,j,ei,ej,hij,hi,hj⟩ := binary_split hN ha h.left h.right h.ne
  have va := (ReflTransGen.single ei).trans hi
  have vc := (ReflTransGen.single ej).trans hj
  have f {x} := split_away hN ha ei ej hij (y:=x)
  have g {x} := split_away hN ha ej ei hij.symm (y:=x)
  rcases choose_split hN ha ei ej hij (force h.acy ha va vc) h.first with iy|jy <;>
    rcases choose_split hN ha ei ej hij (force h.acu ha va vc) h.last with iu|ju
  · exact (f hj (force h.yuc ha iy iu)).elim
  · exact .inl ⟨⟨i,hi,iy,f hj,f ju⟩,⟨j,hj,ju,g hi,g iy⟩⟩
  · exact .inr ⟨⟨i,hi,iu,f hj,f jy⟩,⟨j,hj,jy,g hi,g iu⟩⟩
  exact (g hi (force h.yua ha jy ju)).elim

end Recognition
end NearStackProof
