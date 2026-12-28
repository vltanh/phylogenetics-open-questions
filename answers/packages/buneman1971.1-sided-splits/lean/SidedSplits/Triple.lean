module
public import SidedSplits.Distance
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

variable {D : Dissimilarity X} {w : Finset X → ℝ} {t : ℝ}

theorem partition (w : Finset X → ℝ) (x y z : X) :
    directed w x y =
    directed (window w x y) x z + directed (window w x y) z y := by
  simp only [directed,window,← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> by_cases c : z ∈ A <;> simp [a,b,c]

theorem fork_symm (w : Finset X → ℝ) (x y z : X) :
    directed (window w x y) x z = directed (window w x z) x y := by
  simp only [directed,window]
  apply sum_congr rfl
  intro A _
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> by_cases c : z ∈ A <;> simp [a,b,c]

theorem slack (hw : ∀ A, 0 ≤ w A) (x y z : X) :
    directed (window w x y) x z + directed w z y ≤ directed w x y + directed w z x := by
  simp only [directed,window,← sum_add_distrib]
  apply sum_le_sum
  intro A _
  by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> by_cases c : z ∈ A <;> simp [a,b,c,hw]

omit [DecidableEq X] [Fintype X] in
theorem inner (hD : IsDissimilarity D) (x y z : X) (t : ℝ) :
    radius D t x y z - radius D t x y x =
      (1+t)/2 * D x z + (1-t)/2 * (D x y - D y z) := by
  rw [radial,contrast,hD.2.1,hD.2.2 z y]
  ring

theorem fork_lower (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A)
    (fit : Fits D t w) (dist : ∀ x y, directed w x y = D x y) (x y z : X) :
    D x y ≤ directed (window w x y) x z ∨
    (1+t)/2 * D x z + (1-t)/2 * (D x y - D y z) ≤ directed (window w x y) x z := by
  have h := (layers _ _ (win_nn hw x y) (order_window fit x y) z y).1
  have e := partition w x y z
  rw [dist x y] at e
  have bounds := ends hD t x y
  have k := inner hD x y z t
  rcases le_max_iff.mp h with le|le
  · left; linarith
  · right; linarith

theorem fork_upper (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A)
    (fit : Fits D t w) (x y z : X) :
    directed (window w x y) x z ≤
      max 0 ((1+t)/2 * D x y + (1-t)/2 * (D x z - D y z)) := by
  have h := (layers _ _ (win_nn hw x z) (order_window fit x z) x y).1
  rwa [fork_symm w x z,inner hD,hD.2.2 z y] at h

theorem strict_triangle (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A)
    (fit : Fits D t w) (dist : ∀ x y, directed w x y = D x y) (ht : 0 < t)
    (x y z : X) (hy : 0 < D x y) (hz : 0 < D x z) :
    D y z < D x y + D x z := by
  have h := slack hw x y z
  rw [dist z y,dist x y,dist z x,hD.2.2 z y,hD.2.2 z x] at h
  have nonneg : 0 ≤ directed (window w x y) x z := by
    apply sum_nonneg
    intro A _
    split
    · exact win_nn hw _ _ _
    · exact le_rfl
  by_contra! le
  have e : D y z = D x y + D x z := by linarith
  rcases fork_lower hD hw fit dist x y z with h'|h'
  · linarith
  · rw [e] at h'
    linarith [mul_pos ht hz]

theorem no_spread (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A)
    (fit : Fits D t w) (dist : ∀ x y, directed w x y = D x y)
    (ht : 0 < t) (lt : t < 1) (x y z : X) (hy : 0 < D x y) (hz : 0 < D x z) :
    D x z ≤ D x y := by
  by_contra! ne
  have pos : 0 < D y z := by
    have triangle : directed w x z ≤ directed w x y + directed w y z := by
      simp only [directed,← sum_add_distrib]
      apply sum_le_sum
      intro A _
      by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> by_cases c : z ∈ A <;> simp [a,b,c,hw]
    rw [dist,dist,dist] at triangle
    linarith
  have a := strict_triangle hD hw fit dist ht y x z (by rwa [hD.2.2]) pos
  rw [hD.2.2 y x] at a
  have b := strict_triangle hD hw fit dist ht x y z hy hz
  have q := fork_upper hD hw fit x y z
  have pq := mul_pos (sub_pos.mpr lt) (sub_pos.mpr a)
  have nq := mul_pos ht (sub_pos.mpr ne)
  have hq := mul_pos (sub_pos.mpr lt) (sub_pos.mpr b)
  rcases fork_lower hD hw fit dist x y z with lo|lo <;> rcases le_max_iff.mp q with qi|qi
  · linarith
  · linarith
  · linarith [mul_pos ht hz]
  · linarith

theorem rigid (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A)
    (fit : Fits D t w) (ht : 0 < t) (lt : t < 1) (fix : reconstructionUsing w t = D) :
    Ultra D ∧ Flat D := by
  have dist := dist_of_fixed hD hw fit lt fix
  have eq : Flat D := by
    intro x y z hy hz
    exact le_antisymm (no_spread hD hw fit dist ht lt x z y hz hy)
      (no_spread hD hw fit dist ht lt x y z hy hz)
  refine ⟨?_,eq⟩
  intro x y z
  rcases (hD.1 x y).eq_or_lt with p|p
  · rw [← p]
    exact le_max_of_le_left (hD.1 _ _)
  rcases (hD.1 x z).eq_or_lt with l|l
  · have triangle : directed w x y ≤ directed w x z + directed w z y := by
      simp only [directed,← sum_add_distrib]
      apply sum_le_sum
      intro A _
      by_cases a : x ∈ A <;> by_cases b : y ∈ A <;> by_cases c : z ∈ A <;> simp [a,b,c,hw]
    rw [dist,dist,dist,← l,zero_add,hD.2.2 z y] at triangle
    exact le_max_of_le_right triangle
  · exact le_max_of_le_left (eq x y z p l).le

end SidedSplits
