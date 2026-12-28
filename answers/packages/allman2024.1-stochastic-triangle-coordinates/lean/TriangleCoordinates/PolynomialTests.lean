module

public import TriangleCoordinates.RootDefs
public import TriangleCoordinates.Main
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
namespace TriangleCoordinates

noncomputable section

open Polynomial

theorem degree_bounds (o : Coordinates) :
    (pp o).natDegree ≤ 2 ∧ (X*C (delta o) - pp o).natDegree ≤ 2 ∧
    (hp₁ o).natDegree ≤ 3 ∧ (hp₂ o).natDegree ≤ 3 ∧
    (X*pp o*up o-C (delta o)*hp₁ o).natDegree ≤ 4 ∧
    (pp o*vp o*C (delta o)-X*hp₂ o).natDegree ≤ 4 := by
  simp only [pp,hp₁,hp₂,up,vp]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> compute_degree!

theorem roots_bound (l : List (Polynomial ℝ)) :
    (rootsOf l).card ≤ (l.map Polynomial.natDegree).sum := by
  induction l with
  | nil => simp [rootsOf]
  | cons p l ih =>
    rw [rootsOf,List.map_cons,List.sum_cons]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Multiset.toFinset_card_le _).trans (card_roots' _)) ih)

theorem root_count (o : Coordinates) : (rootsOf (strictTests o ++ weakTests o)).card ≤ 18 := by
  have hb := roots_bound (strictTests o ++ weakTests o)
  simp only [strictTests,weakTests,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero] at hb
  obtain ⟨a,b,c,d,e,f⟩ := degree_bounds o
  exact hb.trans (by omega)

theorem root_mem (p : Polynomial ℝ) (l : List (Polynomial ℝ)) (hp : p ∈ l)
    (hn : p ≠ 0) (x : ℝ) (hx : p.eval x = 0) : x ∈ rootsOf l := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [rootsOf,Finset.mem_union]
    rcases List.mem_cons.mp hp with rfl|h
    · exact Or.inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hx))
    · exact Or.inr (ih h)

theorem root_tests (o : Coordinates) (ho : Basic o) (r : ℝ) :
    Feasible o r ↔ delta o/(1-o.c) < r ∧ r < 1-o.d ∧
    (∀ p ∈ strictTests o, 0 < p.eval r) ∧ (∀ p ∈ weakTests o, 0 ≤ p.eval r) := by
  rw [feasible_signs o r ho]
  simp [strictTests,weakTests,pp,hp₁,hp₂,up,vp,U,V,P,H₁,H₂,mul_comm (delta o) r]
  tauto

end

end TriangleCoordinates
