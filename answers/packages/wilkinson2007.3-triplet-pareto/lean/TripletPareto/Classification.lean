module

public import TripletPareto.Profiles

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000

theorem has_dual (P I : List Nat) (h : checkPairs P I = true)
    (v : Nat) (m : v ∈ P) : ∃ z, dualCheck v z = true := by
  induction P generalizing I with
  | nil => contradiction
  | cons x xs ih =>
    cases I with
    | nil => contradiction
    | cons n ns =>
      rw [checkPairs,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨_,h.1⟩
      exact ih _ h.2 u

theorem dual_entry (y d : Nat) (L : Mixture) (h : dualCheck y (d,L) = true) :
    0 < d ∧ (∀ u ∈ L, u.1 ∈ supportSix) ∧
    ∀ v ∈ supportSix, mass L * overlapBits v basePattern + d * overlapBits v y ≤
          blend L (overlapBits v) + d * overlapBits v basePattern := by
  simp only [dualCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨p,ub,m⟩,c⟩ := h
  refine ⟨p,m,?_⟩
  rw [packed_exact,pack_scale,packed_exact,pack_scale,← pack_add,
    blend_exact,pack_scale,← pack_add] at c
  rw [Nat.add_mul] at ub
  apply digit_comparison _ _ _ _ _ c
  · intro v
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left _ (entry_bound _ _))
      (Nat.mul_le_mul_left _ (entry_bound _ _))) ub
  · intro v
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (blend_bound _ _)
      (Nat.mul_le_mul_left _ (entry_bound _ _))) ub

theorem dual_profile (P : List Tree) (p : ∀ s ∈ P, patternOf s ∈ supportSix)
    (y d : Nat) (L : Mixture) (h : dualCheck y (d,L) = true) :
    mass L * profilePoints P basePattern + d * profilePoints P y ≤
      blend L (profilePoints P) + d * profilePoints P basePattern := by
  induction P with
  | nil => simp [profilePoints,blend]
  | cons x xs ih =>
    have u := ih (fun v m => p v (by simp [m]))
    have z := (dual_entry _ _ _ h).2.2 _ (p x (by simp))
    unfold profilePoints at u ⊢
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,blend_add]
    omega

theorem base_support (P : List Tree) (p : ∀ s ∈ P, preserves 63 s) :
    3 * profilePoints P basePattern + (if ∀ s ∈ P, patternOf s ∈ supportSix then 0 else 1) ≤
      profilePoints P 1027946624326791681 + profilePoints P 792773172645596685 +
        profilePoints P 576547674928398375 := by
  induction P with
  | nil => simp [profilePoints]
  | cons x xs ih =>
    have u := ih (fun v m => p v (by simp [m]))
    have z := base_rows.2.2 _ (in_ballots (p x (by simp)))
    unfold profilePoints at u ⊢
    simp only [List.map_cons,List.sum_cons,List.forall_mem_cons]
    by_cases hx : patternOf x ∈ supportSix <;>
      by_cases xs' : ∀ s ∈ xs, patternOf s ∈ supportSix <;>
      simp only [hx,xs',and_self,true_and,false_and,↓reduceIte] at z u ⊢ <;> omega

/-- `thm:classify` On unanimous inputs the balanced witness maximizes precisely on the specified support and score inequalities. -/
theorem balanced_iff (P : List Tree) (p : ∀ s ∈ P, preserves 63 s) :
    let G : List Nat := [1027946624326791681,792773172645596685,576547674928398375,
      1008881110705205283,792773190649921583,54059731405178373]
    (∀ t, completeTree 63 t → agreement P t ≤ agreement P witness) ↔
      (∀ s ∈ P, patternOf s ∈ G) ∧ (∀ y ∈ G, profilePoints P y ≤ agreement P witness) := by
  intro G
  have pw : profilePoints P basePattern = agreement P witness := by
    rw [base_rows.1,decode_profile]
  constructor
  · intro mx
    have high (y) (hy : y ∈ supportSix) : profilePoints P y ≤ agreement P witness := by
      obtain ⟨t,ht,rfl⟩ := realize_ballot (base_rows.2.1 _ hy)
      rw [decode_profile]
      exact mx t ht.1
    refine ⟨?_,high⟩
    have a := high 1027946624326791681 (by decide)
    have b := high 792773172645596685 (by decide)
    have c := high 576547674928398375 (by decide)
    have u := base_support P p
    rw [pw] at u
    change ∀ s ∈ P, patternOf s ∈ supportSix
    split at u
    · assumption
    omega
  · rintro ⟨sup,b⟩ t ⟨v,e⟩
    have m := pattern_mem t v
    rw [e] at m
    obtain ⟨⟨d,L⟩,h⟩ := has_dual _ _ dual_table _ m
    obtain ⟨pos,mem,_⟩ := dual_entry _ _ _ h
    have z := dual_profile P sup _ _ _ h
    have l := blend_upper L (profilePoints P) 0 (agreement P witness)
      (fun u m => b _ (mem _ m))
    rw [pw,decode_profile] at z
    have bd : d * agreement P t ≤ d * agreement P witness := by omega
    exact Nat.le_of_mul_le_mul_left bd pos

end
end TripletPareto
