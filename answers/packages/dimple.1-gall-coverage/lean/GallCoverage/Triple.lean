module

public import GallCoverage.Schedule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma triple_block_bounds {n s : ℕ} (hs : 3 ≤ s) (hn : s ≤ n) :
    let m := (n + s/3 - 1)/(s/3)
    3 ≤ m ∧ m ≤ 10*(n/s) := by
  intro m
  have ps : 0 < s := by omega
  have pb : 0 < s/3 := by omega
  have pq := Nat.div_pos hn ps
  refine ⟨(Nat.le_div_iff_mul_le pb).mpr (by omega),(Nat.div_le_iff_le_mul pb).mpr ?_⟩
  have lt : n < (n/s+1)*s := (Nat.div_lt_iff_lt_mul ps).mp (Nat.lt_succ_self _)
  have h := (Nat.mul_le_mul_left (n/s+1) (show s ≤ 5*(s/3) by omega)).trans
    (show (n/s+1)*(5*(s/3)) ≤ 10*(n/s)*(s/3) by
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega))
  omega

lemma triple_colors {m q : ℕ} (large : 3 ≤ m) (pos : 0 < q) (size : m ≤ 10*q) :
    3 * (m-1).choose (3-1) + m.choose 3 / q + 1 ≤ 4*m^2 := by
  have h2 : m.choose 2 * 2 ≤ m^2 := by
    rw [Nat.choose_two_right,Nat.pow_two]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
  have h3 : m.choose 3 * 6 ≤ 10*m^2*q := by
    calc
      _ = (m.choose 2 * 2)*(m-2) := by
        rw [show 6 = (2+1)*2 by rfl,←Nat.mul_assoc,Nat.choose_succ_right_eq]
        ring
      _ ≤ m^2 * (10*q) := Nat.mul_le_mul h2 (by omega)
      _ = _ := by ring
  have hq : (m.choose 3/q)*6 ≤ 10*m^2 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans h3
  have h1 := Nat.choose_le_choose 2 (show m-1 ≤ m by omega)
  have lo : 9 ≤ m^2 := by nlinarith
  change 3 * (m-1).choose 2 + _ + 1 ≤ _
  omega

/-- `thm:triple` -/
theorem four_square_schedule {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (within : s ≤ taxa.card) :
    ∃ runs : List (List (Finset X)),
      runs.length ≤ 4 * ((taxa.card + (s/3) - 1)/(s/3))^2 ∧
      (∀ run ∈ runs, partitionsTaxa taxa s run ∧
        fullBinsThenRemainder s (taxa.card % s) run) ∧
      tripleCovers taxa (runs.flatten.toFinset) (fun _ _ _ => True) := by
  obtain ⟨runs,size,pa,hit⟩ := schedule taxa s 3 (by decide) capacity within
  obtain ⟨m,h⟩ := triple_block_bounds capacity within
  refine ⟨runs,size.trans (triple_colors m (Nat.div_pos within (by omega)) h),pa,?_⟩
  intro x hx y hy z hz xy xz yz _
  have s : ({x,y,z} : Finset X) ⊆ taxa := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hx,hy,hz⟩
  obtain ⟨Y,hY,sub⟩ := hit _ s (card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩)
  exact ⟨Y,hY,sub (by simp),sub (by simp),sub (by simp)⟩

/-- `thm:triple` -/
theorem quadratic_capacity_schedule {X : Type*} [DecidableEq X]
    (taxa : Finset X) (s : ℕ) (capacity : 3 ≤ s) (within : s ≤ taxa.card) :
    ∃ runs : List (List (Finset X)),
      runs.length ≤ 16 * ((taxa.card + (s/3) - 1)/(s/3))^2 ∧
      (∀ run ∈ runs, partitionsTaxa taxa s run ∧
        fullBinsThenRemainder s (taxa.card % s) run) ∧
      tripleCovers taxa (runs.flatten.toFinset) (fun _ _ _ => True) := by
  obtain ⟨runs,size,pa,hit⟩ := four_square_schedule taxa s capacity within
  exact ⟨runs,size.trans (Nat.mul_le_mul_right _ (by decide)),pa,hit⟩

/-- `lem:field` -/
theorem triple_color_matching {F : Type*} [Field F]
    (a b c x y : F) (sameSum : a+b+c = a+x+y)
    (samePairs : a*b+a*c+b*c = a*x+a*y+x*y) :
    (b = x ∧ c = y) ∨ (b = y ∧ c = x) := by
  have hz : (b-x)*(b-y) = 0 := by
    linear_combination (a+b) * sameSum - samePairs
  rcases mul_eq_zero.mp hz with h|h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linear_combination sameSum - h⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linear_combination sameSum - h⟩

/-- `lem:prefix` -/
theorem prescribed_prefix_pack (capacity x y z : ℕ)
    (hy : 0 < y) (hz : 0 < z) (total : x+y+z ≤ capacity) :
    x ≤ capacity ∧ y ≤ capacity-x ∧ z ≤ capacity-x-y := by
  have _ := hy
  have _ := hz
  omega

end GallCoverageProof
