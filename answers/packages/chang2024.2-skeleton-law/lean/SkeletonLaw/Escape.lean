module
public import SkeletonLaw.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem relocation {I O : Type*} (s : Finset I) (t : Finset O)
    (take : I → O) (p : I → ℝ) (q : O → ℝ) (D : ℝ)
    (fit : ∀ i ∈ s, take i ∈ t) (inj : Set.InjOn take s)
    (bound : ∀ i ∈ s, p i ≤ D * q (take i))
    (pos : ∀ o ∈ t, 0 ≤ D * q o) :
    ∑ i ∈ s, p i ≤ D * ∑ o ∈ t, q o := by
  rw [mul_sum]
  have sub : s.image take ⊆ t := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact fit i hi
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun o ho _ => pos o ho))
  rw [sum_image inj]
  exact sum_le_sum bound

theorem fixedRoot (p c : ℕ → ℝ) (ρ : ℝ) (hr : 0 < ρ)
    (pc : ∀ k, 0 < c k) (step : ∀ k, p k * ρ * ratio c k ≤ p (k+1))
    (k j : ℕ) : p k * (ρ^j * c (k+j)) ≤ p (k+j) * c k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have g := ih
    have b := step (k+j)
    unfold ratio at b
    rw [← mul_div_assoc,div_le_iff₀ (pc (k+j))] at b
    have u := mul_le_mul_of_nonneg_right g (show 0 ≤ ρ*c (k+j+1) by have := pc (k+j+1); positivity)
    have w := mul_le_mul_of_nonneg_right b (pc k).le
    rw [pow_succ]
    apply le_of_mul_le_mul_right _ (pc (k+j))
    rw [← Nat.add_assoc]
    nlinarith only [u,w]

theorem escape (p c : ℕ → ℝ) (ρ b : ℝ) (hr : 0 < ρ) (hb : 0 < b)
    (pc : ∀ k, 0 < c k) (pp : ∀ k, 0 ≤ p k) (lower : ∀ k, b ≤ ρ^k * c k)
    (step : ∀ k, p k * ρ * ratio c k ≤ p (k+1))
    (total : ∀ k n, ∑ j ∈ range n, p (k+j) ≤ 1) (k : ℕ) : p k = 0 := by
  by_contra bad
  have hp := lt_of_le_of_ne (pp k) (Ne.symm bad)
  have u : 0 < p k * b := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (c k * ρ^k / (p k*b))
  rw [div_lt_iff₀ u] at hn
  have g (j : ℕ) : p k * b ≤ p (k+j) * (c k * ρ^k) := by
    have t := mul_le_mul_of_nonneg_left (lower (k+j)) hp.le
    rw [pow_add] at t
    have r := mul_le_mul_of_nonneg_right (fixedRoot p c ρ hr pc step k j) (pow_nonneg hr.le k)
    nlinarith only [t,r]
  have s := sum_le_sum (s:=range n) (fun i _ => g i)
  rw [sum_const,card_range,nsmul_eq_mul,← sum_mul] at s
  exact hn.not_ge (s.trans (mul_le_of_le_one_left (by have := pc k; positivity) (total k n)))

theorem early (R M ρ x q : ℝ) (near : x*M ≤ R) (bound : R ≤ ρ*M*q)
    (hm : 0 < M) (hr : 0 < ρ) : 1-q ≤ (ρ-x)/ρ := by
  rw [le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ hm
  nlinarith

theorem late (h : ℕ → ℕ) (m s : ℕ) (fit : s ≤ m) (pos : 0 < m)
    (bounds : ∀ i < s, 1 ≤ h i ∧ h i ≤ m-i) :
    (∏ i ∈ range s, (1 - 1 / (h i : ℝ))) ≤ ((m:ℝ)-s)/m := by
  induction s with
  | zero => simp [ne_of_gt (show (0:ℝ) < m by positivity)]
  | succ s ih =>
    have p := (bounds s (Nat.lt_succ_self _))
    have l : 1 ≤ (h s : ℝ) := by exact_mod_cast p.1
    have r : (h s : ℝ) ≤ (m:ℝ)-s := by
      rw [le_sub_iff_add_le]; exact_mod_cast (show h s+s ≤ m by omega)
    have d : (0:ℝ) < (m:ℝ)-s := by linarith
    have t : 0 ≤ 1 - 1 / (h s:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le one_pos l |>.trans (by norm_num))
    rw [prod_range_succ]
    apply le_trans (mul_le_mul_of_nonneg_right (ih (by omega) (fun i e => bounds i (by omega))) t)
    have q := one_div_le_one_div_of_le (show 0 < (h s:ℝ) by linarith) r
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left q 1) (show 0 ≤ ((m:ℝ)-s)/m by positivity))
    rw [Nat.cast_succ]
    apply le_of_eq
    field_simp
    ring

end SkeletonLaw
