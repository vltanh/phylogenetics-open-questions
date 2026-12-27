module

public import ExplicitCover.RawMatches
public import ExplicitCover.Defs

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

def twig (r x y : ℕ) : Network := ⟨r,{(r,x),(r,y)}⟩

lemma twig_nodes (r x y : ℕ) : (twig r x y).nodes = {r,x,y} := by
  ext u
  simp [twig,nodes]
  tauto

lemma twig_out (a : x ≠ y) (r : ℕ) : (twig r x y).outDegree r = 2 :=
  out_two.mpr ⟨x,y,a,by ext; simp [twig,E,arcRel]⟩

lemma twig_leaf (a : r ≠ x) (b : r ≠ y) : (twig r x y).leaves = {x,y} := by
  ext u
  rw [mem_leaf,twig_nodes]
  simp [twig,E,arcRel]
  grind

lemma twig_binary (a : r ≠ x) (b : r ≠ y) (c : x ≠ y) : (twig r x y).Binary := by
  have path {u v} (p : (twig r x y).Before u v) : u = r ∧ (v = x ∨ v = y) := by
    induction p with
    | single e => simp [twig,E,arcRel] at e; tauto
    | tail _ k ih => simp [twig,E,arcRel] at k;grind
  refine ⟨by simp [twig,E,arcRel,a,b],.inl (twig_out c _),fun v h => ?_,?_⟩
  · have := path h
    grind
  intro v hv ne
  rw [twig_nodes] at hv
  change v ≠ r at ne
  simp only [mem_insert,mem_singleton] at hv
  have leaf : v ∈ (twig r x y).leaves := by rw [twig_leaf a b];simp;tauto
  refine .inl ⟨in_one.mpr ⟨r,parents_unique.mpr ?_⟩,.inl (mem_leaf.mp leaf).2⟩
  intro u
  simp [twig,E,arcRel]
  tauto

lemma twig_tree (a : r ≠ x) (b : r ≠ y) (c : x ≠ y) : (twig r x y).Tree := by
  have h := twig_binary a b c
  refine ⟨h,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro u hu
  obtain ⟨m,d⟩ := mem_ret.mp hu
  by_cases e : u = r
  · subst u;have z := h.1;change (twig r x y).inDegree r = 0 at z;omega
  rw [twig_nodes] at m
  have k := h.loose.leaf u (by rw [twig_leaf a b];simp at m ⊢;tauto)
  omega

lemma twig_pick (a : r ≠ x) (b : r ≠ y) (c : x ≠ y) :
    (twig r x y).pick (x,y) = tip y := by
  have mask : (twig r x y).trim (r,x) = ⟨r,{(r,y)}⟩ := by
    refine Network.ext rfl ?_
    ext i
    simp [trim,twig]
    grind
  have h := twig_leaf a b
  have act : (twig r x y).PickAt (x,y) (r,x) :=
    ⟨c,by rw [h];simp,by rw [h];simp,r,r,parents_unique.mpr (by simp [twig,E,arcRel]),
      parents_unique.mpr (by simp [twig,E,arcRel]),.inl ⟨rfl,rfl⟩⟩
  have t := twig_binary a b c
  apply (act.moves t).1.unique _ (act.moves t).2 (tip_binary _).stable
  apply ReflTransGen.single
  refine ⟨(act.loose t).toRooted,r,y,⟨?_,.inl rfl⟩,?_⟩
  · rw [mask]
    exact children_unique.mpr (by simp [E,arcRel])
  rw [mask]
  refine Network.ext ?_ ?_
  · simp [tip,splice,remap]
  ext a
  simp [tip,splice]

lemma twig_skip (a : r ≠ x) (b : r ≠ y) (c : x ≠ y) :
    (twig r x y).Display (tip y) := by
  have t := twig_binary a b c
  have h := twig_leaf a b
  have act : (twig r x y).PickAt (x,y) (r,x) :=
    ⟨c,by rw [h];simp,by rw [h];simp,r,r,parents_unique.mpr (by simp [twig,E,arcRel]),
      parents_unique.mpr (by simp [twig,E,arcRel]),.inl ⟨rfl,rfl⟩⟩
  refine ⟨(tip_binary y).stable,_,⟨trim_below _ _,(act.loose t).toRooted,
      trim_leaf_sub (act.legal t).1⟩,?_⟩
  rw [← twig_pick a b c]
  exact (act.moves t).1

end
end Network
end Raw

end ExplicitCover
