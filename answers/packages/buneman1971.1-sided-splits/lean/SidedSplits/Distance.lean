module
public import SidedSplits.Layers
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SidedSplits
open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

variable {D : Dissimilarity X} {w : Finset X → ℝ} {t : ℝ}

omit [Fintype X] in
theorem win_nn (hw : ∀ A, 0 ≤ w A) (x y : X) (A : Finset X) :
    0 ≤ window w x y A := by unfold window; split <;> simp [hw]

theorem win_eq (w : Finset X → ℝ) (x y : X) :
    directed (window w x y) x y = directed w x y := by
  simp [directed,window]
  apply sum_congr rfl
  intro A _
  split <;> simp_all

omit [Fintype X] [DecidableEq X] in
theorem radial (D : Dissimilarity X) (t : ℝ) (x y b c : X) :
    radius D t x y c - radius D t x y b = contrast D t x b c y := by
  simp only [radius,contrast]
  ring

omit [Fintype X] [DecidableEq X] in
theorem ends (hD : IsDissimilarity D) (t : ℝ) (x y : X) :
    radius D t x y y - radius D t x y x = D x y := by
  rw [radial,contrast,hD.2.1,hD.2.1]
  ring

omit [Fintype X] in
theorem order_window (fit : Fits D t w) (x y : X) :
    orderedBy (window w x y) (radius D t x y) := by
  intro A p b hb c hc
  unfold window at p ⊢
  split at p
  · rename_i h
    rw [ite_eq_left h,radial]
    exact fit A p x h.1 b hb c hc y h.2
  · exact False.elim (lt_irrefl _ p)

theorem distance_bound (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A)
    (fit : Fits D t w) (x y : X) : directed w x y ≤ D x y := by
  have h := (layers _ _ (win_nn hw x y) (order_window fit x y) x y).1
  rwa [win_eq,ends hD,max_eq_right (hD.1 x y)] at h

theorem distance_eq (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A) (fit : Fits D t w)
    (x y : X)
    (lower : ∀ A : Finset X, x ∈ A → y ∉ A → ∀ r : ℝ, 0 < r →
      (∀ b ∈ A, ∀ c ∉ A, r ≤ contrast D t x b c y) → r ≤ w A) :
    directed w x y = D x y := by
  apply le_antisymm (distance_bound hD hw fit x y)
  have h := (layers _ _ (win_nn hw x y) (order_window fit x y) x y).2
  rw [win_eq,ends hD] at h
  apply h
  intro A hx hy r hr bound
  simp only [radial] at bound
  simpa [window,hx,hy] using lower A hx hy r hr bound

theorem shared_symm (w : Finset X → ℝ) (x y : X) :
    sharedAt w x y = sharedAt w y x := by simp [sharedAt,and_comm]

theorem level_eq (hD : IsDissimilarity D) (dist : ∀ x y, directed w x y = D x y)
    (x : X) : totalAt w x = height w := by
  have constant (y : X) : totalAt w y = totalAt w x := by
    have e := dist y x
    rw [dir_total,hD.2.2 y x,← dist x y,dir_total,shared_symm w x y] at e
    linarith
  have eq : Set.range (totalAt w) = {totalAt w x} := by
    ext r
    exact ⟨by rintro ⟨y,rfl⟩; exact constant y,fun h => ⟨x,(show r = _ from h).symm⟩⟩
  rw [height,eq,csSup_singleton]

theorem fixed_of_dist (hD : IsDissimilarity D) (dist : ∀ x y, directed w x y = D x y)
    (t : ℝ) : reconstructionUsing w t = D := by
  funext x y
  by_cases h : x = y
  · subst y; simp [reconstructionUsing,hD.2.1]
  rw [reconstructionUsing,ite_eq_right h,← dist x y,dir_total,level_eq hD dist x,
    level_eq hD dist y]
  ring

theorem dist_of_fixed (hD : IsDissimilarity D) (hw : ∀ A, 0 ≤ w A) (fit : Fits D t w)
    (ht : t < 1) (fix : reconstructionUsing w t = D) :
    ∀ x y, directed w x y = D x y := by
  intro x y
  obtain ⟨z,_,top⟩ := exists_max_image (univ : Finset X) (totalAt w) ⟨x,mem_univ x⟩
  have e : height w = totalAt w z := by
    apply le_antisymm
    · apply csSup_le (show (Set.range (totalAt w)).Nonempty from ⟨_,z,rfl⟩)
      rintro _ ⟨i,rfl⟩
      exact top i (mem_univ i)
    · exact le_csSup (Set.finite_range _).bddAbove ⟨z,rfl⟩
  have all (i : X) : totalAt w i = height w := by
    by_cases h : z = i
    · rw [← h,e]
    have step := distance_bound hD hw fit z i
    rw [dir_total,← fix,reconstructionUsing,ite_eq_right h,e] at step
    rw [e]
    have pos : 0 < 1-t := by linarith
    apply le_antisymm (top i (mem_univ i))
    by_contra! gt
    linarith [mul_pos pos (sub_pos.mpr gt)]
  by_cases h : x = y
  · subst y
    simp [directed,hD.2.1]
  rw [dir_total,← fix,reconstructionUsing,ite_eq_right h,all x,all y]
  ring

end SidedSplits
