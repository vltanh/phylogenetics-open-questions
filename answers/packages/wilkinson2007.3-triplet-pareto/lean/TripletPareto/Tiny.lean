module

public import TripletPareto.Dominance

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def avoidingMixes : List Mixture :=
  [[(16,1),(1048576,1)],
   [(206158430480,8),(206176256000,8),(2097202,3),(3145762,3)],
   [(68770856960,7),(137438954256,3),(50331696,7),(3146496,3)],
   [(137438954256,7),(68770856960,3),(3146496,7),(50331696,3)],
   [(137438953776,1),(68739399680,1)],
   [(2097202,1),(3145762,1)]]

theorem tiny_mixture :
    ∀ M ∈ ([7,15] : List Mask), ∀ w ∈ ballots M, ∃ L ∈ avoidingMixes,
      (∀ z ∈ L, z.1 ∈ challengers M) ∧
      ∀ v ∈ challengers M, mass L * overlapBits v w + 1 ≤ blend L (overlapBits v) := by
  decide +kernel

theorem realize_avoider {M : Mask} {w : Nat} (h : w ∈ challengers M) :
    ∃ t, completeTree M t ∧ ¬Displays t (0,1,2) ∧ patternOf t = w := by
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  obtain ⟨t,k,rfl⟩ := pattern_realized _ _ a
  refine ⟨t,k,?_,rfl⟩
  intro d
  have y := (first_request _).mpr d
  change (!(patternOf t).testBit 0) = true at b
  rw [y] at b
  contradiction

/-- `thm:four` Through four labels every tree displaying an unsupported triple is strictly outscored by one avoiding it. -/
theorem unsupported_improves (M : Mask) (m : M ∈ ([7,15] : List Mask)) (P : List Tree)
    (ne : P ≠ []) (p : ∀ s ∈ P, completeTree M s ∧ ¬Displays s (0,1,2))
    (t : Tree) (c : completeTree M t) (e : Displays t (0,1,2)) :
    ∃ u, completeTree M u ∧ ¬Displays u (0,1,2) ∧ agreement P t < agreement P u := by
  obtain ⟨L,_,g,f⟩ := tiny_mixture M m _ (in_ballots ⟨c,e⟩)
  have b := profile_compare _ _ _ _ f P (fun x a => in_challengers (p x a).1 (p x a).2)
  rw [Nat.mul_one] at b
  have len : 0 < P.length := by cases P <;> simp_all
  apply Classical.byContradiction
  intro no
  have low (z) (h : z ∈ L) :
      profilePoints P z.1 + 0 ≤ profilePoints P (patternOf t) := by
    obtain ⟨u,a,d,q⟩ := realize_avoider (g z h)
    rw [← q,decode_profile,decode_profile,Nat.add_zero]
    exact Nat.le_of_not_lt (fun l => no ⟨u,a,d,l⟩)
  have v := blend_upper L (profilePoints P) 0 (profilePoints P (patternOf t)) low
  omega

end
end TripletPareto
