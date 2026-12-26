module

public import InversionMoments.Defs

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset

theorem kernel_step (n : ℕ) (x : ℝ) :
    kernel (n+2) x = kernel n x + 2 + 2 * Real.cos ((n+1)*x) := by
  unfold kernel
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have inner : ∀ i : ℕ, ((n + 2 : ℕ) : ℝ) - 1 - 2 * ((i + 1 : ℕ) : ℝ) =
      (n : ℝ) - 1 - 2 * i := by intro i; push_cast; ring
  simp_rw [inner]
  push_cast
  rw [show ((n : ℝ) - 1 - 2 * n) * x = -((n+1) * x) by ring,
    Real.cos_neg, show ((n : ℝ) + 2 - 1 - 2 * 0) * x = (n+1)*x by ring]
  ring

private theorem kernel_orthogonal {L : ℕ} (theta v : Fin L → ℝ)
    (h : Matrix.vecMul v (design theta) = 0) :
    ∀ n : ℕ, n < L → ∑ i, v i * Real.cos (n * theta i) = 0 := by
  have hc (k : ℕ) (hk : k < L) : ∑ i, v i * kernel (k+1) (theta i) = 0 :=
    congrFun h ⟨k,hk⟩
  intro n hn
  have hv : ∑ i, v i = 0 := by
    have h1 := hc 0 (by omega)
    have ht (x : ℝ) : kernel 1 x = 2 := by norm_num [kernel]
    simp only [zero_add, ht, ← Finset.sum_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by norm_num)
  cases n with
  | zero => simpa using hv
  | succ k =>
    have hp : ∑ i, v i * kernel k (theta i) = 0 := by
      cases k with
      | zero => simp [kernel]
      | succ j => exact hc j (by omega)
    have hh := hc (k+1) hn
    simp_rw [kernel_step, mul_add, mul_left_comm (v _) 2] at hh
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hp, ← Finset.sum_mul,
      hv, ← Finset.mul_sum] at hh
    push_cast
    linarith

private theorem cos_shift (n : ℕ) (x : ℝ) :
    Real.cos x * Real.cos (n * x) =
      (Real.cos (((n+1 : ℕ) : ℝ)*x) + Real.cos (((if n = 0 then 1 else n-1 : ℕ) : ℝ)*x)) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.cast_succ]
    rw [show ((k : ℝ)+1+1)*x = ((k : ℝ)+1)*x + x by ring, Real.cos_add]
    have h := Real.cos_sub (((k : ℝ)+1)*x) x
    rw [show ((k : ℝ)+1)*x-x = k*x by ring] at h
    rw [h]
    ring

/-- Products of cosine differences isolate each evaluation point. -/
private theorem isolate {L : ℕ} (theta v : Fin L → ℝ)
    (hc : ∀ n : ℕ, n < L → ∑ i, v i * Real.cos (n * theta i) = 0)
    (s : Finset (Fin L)) (n : ℕ) (hn : n + s.card < L) :
    ∑ i, v i * (∏ j ∈ s, (Real.cos (theta i) - Real.cos (theta j))) *
      Real.cos (n * theta i) = 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using hc n (by simpa using hn)
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hn
    let w := fun i => v i * ∏ j ∈ s, (Real.cos (theta i) - Real.cos (theta j))
    have hw (m : ℕ) (hm : m + s.card < L) :
        ∑ i, w i * Real.cos (m * theta i) = 0 := ih m hm
    calc
      _ = ∑ i, ((w i * Real.cos (((n+1 : ℕ) : ℝ) * theta i)
          + w i * Real.cos (((if n = 0 then 1 else n-1 : ℕ) : ℝ) * theta i)) / 2 -
          Real.cos (theta a) * (w i * Real.cos (n * theta i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.prod_insert ha, ← mul_add, mul_div_assoc, ← cos_shift]
        unfold w
        ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw _ (by omega), hw _ (by split_ifs <;> omega), hw _ (by omega)]
        ring

/-- Distinct cosine values suffice for invertibility of the exposure design. -/
theorem design_isUnit {L : ℕ} (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i))) :
    IsUnit (design theta) := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro u w he
  have hv : Matrix.vecMul (u - w) (design theta) = 0 := by
    rw [Matrix.sub_vecMul, sub_eq_zero]; exact he
  apply sub_eq_zero.mp
  ext i
  let s := Finset.univ.erase i
  have hs : 0 + s.card < L := by
    have hi := i.isLt
    simp [s, Finset.card_erase_of_mem]
    omega
  have hx := isolate theta (u - w) (kernel_orthogonal theta _ hv) s 0 hs
  rw [Finset.sum_eq_single i] at hx
  · simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hx
    exact (mul_eq_zero.mp hx).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun eq => (Finset.mem_erase.mp hj).1 (hDistinct eq).symm)
  · intro b _ hb
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩ : b ∈ s)
      (sub_self _), mul_zero, zero_mul]
  · simp

theorem exposure_identifiable (L : ℕ) (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i)))
    (eta zeta : Fin L → ℝ)
    (hMoments : ∀ k, expectedMoment (theta k) eta = expectedMoment (theta k) zeta) :
    eta = zeta := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr (design_isUnit theta hDistinct)
  ext k
  exact neg_injective (Real.exp_injective (hMoments k))

end InversionMoments
