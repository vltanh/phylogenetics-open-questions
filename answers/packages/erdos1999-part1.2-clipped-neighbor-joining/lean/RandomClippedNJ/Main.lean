module
public import RandomClippedNJ.Ball
public import RandomClippedNJ.Inputs
public import RandomClippedNJ.Compare
public import RandomClippedNJ.Group
public import RandomClippedNJ.Near
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem marginFailure {n : ℕ} (d D : Fin n → Fin n → ℝ)
    (cherry : Fin n → Fin n → Prop) (c u v : ℝ) (hn : 6 ≤ n)
    (hc : 0 < c) (he : 2*u + v ≤ c/8) (h : marginEvent d D cherry c u v) :
    allWrong d cherry := by
  obtain ⟨row,htrue,hnear⟩ := h
  intro k l _ hmin
  refine noCherryMinimizer d cherry c (2*u+v) (by simpa) hc he htrue ?_ k l hmin
  intro k l hkl
  obtain ⟨i,j,ne,gap,hi,hj⟩ := hnear k l hkl
  refine ⟨i,j,ne,gap,?_,?_⟩
  · linarith only [hi,(abs_le.mp (row i)).1,(abs_le.mp (row k)).2]
  · linarith only [hj,(abs_le.mp (row j)).1,(abs_le.mp (row l)).2]

theorem wrongLimit (X : ℕ → Type) [∀ n, Fintype (X n)]
    (w : ∀ n, X n → ℝ) (hw : ∀ n x, 0 ≤ w n x) (hw' : ∀ n, ∑ x, w n x = 1)
    (L : ℕ → ℕ) (a c : ℝ) (hc : 0 < c)
    (m D : ∀ n, X n → Fin n → Fin n → ℝ)
    (cherry : ∀ n, X n → Fin n → Fin n → Prop)
    (u v : ℕ → ℝ) (hu : Tendsto u atTop (nhds 0)) (hv : Tendsto v atTop (nhds 0))
    (A : ∀ n, Finset (X n)) (ha : Tendsto (fun n => ∑ x ∈ A n, w n x) atTop (nhds 1))
    (hm : ∀ᶠ n in atTop, ∀ x ∈ A n, marginEvent (clippedTable a (L n) (m n x))
      (D n x) (cherry n x) c (u n) (v n)) :
    Tendsto (fun n => wrongMass (w n) (fun x => clippedTable a (L n) (m n x))
      (cherry n)) atTop (nhds 1) := by
  have small := ((hu.const_mul 2).add hv)
  rw [mul_zero, zero_add] at small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds ?_ ?_
  · filter_upwards [hm,eventually_ge_atTop 6,
      small.eventually_lt_const (show (0:ℝ) < c/8 by positivity)] with n h hn hsmall
    unfold wrongMass
    apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hw n x)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,marginFailure _ _ _ _ _ _ hn hc hsmall.le (h x hx)⟩
  · filter_upwards with n
    unfold wrongMass
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw n x).trans_eq (hw' n)

end RandomClippedNJ
