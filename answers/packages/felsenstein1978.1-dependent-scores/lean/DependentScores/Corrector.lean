module
public import DependentScores.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

private def augmented (K : X → X → ℝ) (p : X → ℝ) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun h x := h x - avg (K x) h + avg p h
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, avg, mul_add, sum_add_distrib]
    ring
  map_smul' r f := by
    funext x
    simp [avg, mul_add, mul_sub, mul_sum, mul_left_comm]

private lemma augmented_mean (K : X → X → ℝ) (p : X → ℝ) (prob : law p)
    (stat : stationary K p) (h : X → ℝ) : avg p (augmented K p h) = avg p h := by
  have invariant : (∑ x, p x * avg (K x) h) = ∑ x, p x * h x := by
    simp only [avg, mul_sum, ← mul_assoc]
    rw [sum_comm]
    unfold stationary at stat
    simp only [← sum_mul, stat]
  change (∑ x, p x * (h x - avg (K x) h + avg p h)) = avg p h
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [invariant, sub_self, zero_add, ← sum_mul, prob.2, one_mul]

private lemma harmonic_constant (K : X → X → ℝ) (rows : ∀ i, law (K i)) (irr : joined K)
    (h : X → ℝ) (hh : ∀ i, h i = avg (K i) h) (x y : X) : h x = h y := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ h ⟨x, mem_univ x⟩
  let S := univ.filter (fun i => h i = h m)
  have hS (i : X) : i ∈ S ↔ h i = h m := by simp [S]
  have hall : S = univ := by
    by_contra hs
    obtain ⟨i, hi, j, hj, hij⟩ := irr S ⟨m, (hS m).mpr rfl⟩ hs
    have hj' : h j < h m := lt_of_le_of_ne (hm j (mem_univ _)) (mt (hS j).mpr hj)
    have hlt : avg (K i) h < ∑ k, K i k * h m := by
      refine sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (hm k hk) ((rows i).1 k)) ?_
      exact ⟨j, mem_univ _, mul_lt_mul_of_pos_left hj' hij⟩
    rw [← sum_mul, (rows i).2, one_mul, ← hh i, (hS i).mp hi] at hlt
    exact lt_irrefl _ hlt
  have hmax (i : X) : h i = h m := (hS i).mp (by rw [hall]; exact mem_univ _)
  exact (hmax x).trans (hmax y).symm

theorem corrector (K : X → X → ℝ) (p g : X → ℝ)
    (rows : ∀ i, law (K i)) (prob : law p) (stat : stationary K p) (irr : joined K) :
    ∃ h : X → ℝ, poisson K p g h := by
  have hinj : Function.Injective (augmented K p) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro h hh
    have hz : avg p h = 0 := by
      rw [← augmented_mean K p prob stat, hh]
      simp [avg]
    have harmonic (x : X) : h x = avg (K x) h := by
      have hx : h x - avg (K x) h + avg p h = 0 := congrFun hh x
      rw [hz, add_zero] at hx
      exact sub_eq_zero.mp hx
    funext x
    calc
      h x = (∑ y, p y) * h x := by rw [prob.2, one_mul]
      _ = avg p h := by
        rw [sum_mul]
        exact sum_congr rfl fun y _ => congrArg (p y * ·) (harmonic_constant K rows irr h harmonic x y)
      _ = 0 := hz
  obtain ⟨h, hh⟩ := (LinearMap.injective_iff_surjective.mp hinj) g
  refine ⟨h, fun x => ?_⟩
  rw [← hh, augmented_mean K p prob stat]
  exact add_sub_cancel_right _ _

end DependentScores
