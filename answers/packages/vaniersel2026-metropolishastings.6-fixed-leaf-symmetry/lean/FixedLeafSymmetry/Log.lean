module

public import FixedLeafSymmetry.Lower

set_option autoImplicit false

@[expose] public section

namespace FixedLeafSymmetry
open Finset Relation FixedLeafSymmetry.Proof

noncomputable section

open scoped Classical

variable {n : ℕ}

variable {r : ℕ}

theorem rigid_weight (n r : ℕ) : (rigid n r : ℝ) ≤ weight n r := by
  have h (x : Tier n r) :
      (if x.rep.Simple ∧ ¬x.rep.Symmetric then (1 : ℝ) else 0) ≤ x.rep.mass := by
    split
    · rename_i he
      simp [Net.mass, he.1, Net.order_rigid he.2]
    exact x.rep.mass_nonneg
  simpa [rigid_eq, weight_eq] using
    (sum_le_sum (s := univ) (fun x _ => h x))

namespace Scale

open Real

/-- The adjacent simple rigid counts have ratio bounded above and below
by fixed multiples of the rank. -/
theorem steps (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ, ∀ r, k ≤ r →
      0 < (rigid n r : ℝ) ∧
      ((r : ℝ)+1) * rigid n r ≤ C * rigid n (r+1) ∧
      (rigid n (r+1) : ℝ) ≤ C * ((r : ℝ)+1) * rigid n r := by
  obtain ⟨D, hd, j, hj⟩ := rigid_comparison
  let C := 25*D+1
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C, hc, 32+j+n, ?_⟩
  intro r hr
  have hu := hj n r hn (by omega)
  have hab := hj n (r+1) hn (by omega)
  have ht (m : ℕ) := (weight_le n m).trans (Nat.cast_le.mpr (simple_total n m))
  refine ⟨pos_of_mul_pos_right ((weight_pos hn (by omega : 2 ≤ r)).trans_le
    ((ht _).trans hu)) hd.le, ?_, ?_⟩
  · calc
      _ ≤ 2 * ((n : ℝ)+r+1) * weight n r :=
        mul_le_mul (by linarith [show (0 : ℝ) ≤ n by positivity, show (0 : ℝ) ≤ r by positivity])
          (rigid_weight n r) (by positivity) (by positivity)
      _ ≤ weight n (r+1) := doubled_growth (by omega)
      _ ≤ D * rigid n (r+1) := (ht _).trans hab
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  have he := (Nat.cast_le (α := ℝ)).mpr (delete_bound n r)
  push_cast at he
  have hm : (arcCount n r : ℝ) ≤ 5 * ((r : ℝ)+1) := by
    exact_mod_cast (show arcCount n r ≤ 5 * (r+1) by unfold arcCount; omega)
  apply le_of_mul_le_mul_left _ (show 0 < (r : ℝ)+1 by positivity)
  refine he.trans ?_
  calc
    _ ≤ (5 * ((r : ℝ)+1))^2 * (D * rigid n r) :=
      mul_le_mul (by gcongr) hu (by positivity) (by positivity)
    _ = ((r : ℝ)+1) * (25 * D * ((r : ℝ)+1) * rigid n r) := by ring
    _ ≤ _ := by unfold C; gcongr; linarith

theorem log_step {u v C : ℝ} (hr : 0 < r) (hc : 1 ≤ C) (hu : 0 < u) (hv : 0 < v)
    (h₁ : ((r : ℝ)+1)*u ≤ C*v) (h₂ : v ≤ C*((r : ℝ)+1)*u) :
    |log v - ((r : ℝ)+1) * log ((r : ℝ)+1)| ≤
      |log u - (r : ℝ)*log r| + (log C + 1) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hcp : 0 < C := by linarith
  have a := log_le_log (by positivity) h₁
  have b := log_le_log hv h₂
  rw [log_mul (by positivity) hu.ne', log_mul hcp.ne' hv.ne'] at a
  rw [log_mul (by positivity) hu.ne', log_mul hcp.ne' (by positivity)] at b
  have q : (r : ℝ) * (log ((r : ℝ)+1) - log r) ≤ 1 := by
    rw [← log_div (by positivity) hp.ne']
    have e := log_le_sub_one_of_pos (show 0 < ((r : ℝ)+1) / r by positivity)
    exact (mul_le_mul_of_nonneg_left e hp.le).trans_eq (by field_simp; ring)
  have p := mul_le_mul_of_nonneg_left (log_le_log hp (le_add_of_nonneg_right zero_le_one)) hp.le
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (log u - (r : ℝ)*log r),
    neg_le_abs (log u - (r : ℝ)*log r)]

theorem rigid_error (hn : 0 < n) : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ r, k ≤ r →
    0 < (rigid n r : ℝ) ∧ |log (rigid n r) - (r : ℝ) * log r| ≤ C*r := by
  obtain ⟨C, hc, j, hj⟩ := steps hn
  let E (r : ℕ) := |log (rigid n r) - (r : ℝ)*log r|
  let L := E (j+1) + (log C + 1)
  have h₀ := log_nonneg hc
  have hp : 0 < L := by unfold L E; positivity
  refine ⟨L, hp, j+1, ?_⟩
  intro r hr
  refine ⟨(hj r (by omega)).1, ?_⟩
  change E r ≤ L * r
  induction r, hr using Nat.le_induction with
  | base =>
    have e : E (j+1) ≤ L := by unfold L; linarith
    exact e.trans (le_mul_of_one_le_right hp.le (by exact_mod_cast (show 1 ≤ j+1 by omega)))
  | succ r hr ih =>
    obtain ⟨ha,h₁,h₂⟩ := hj r (by omega)
    have h := log_step (r := r) (by omega) hc ha (hj (r+1) (by omega)).1 h₁ h₂
    have eq : E (r+1) ≤ E r + (log C + 1) := by simpa [E] using h
    have e : log C + 1 ≤ L := le_add_of_nonneg_left (abs_nonneg _)
    rw [Nat.cast_succ]
    linarith

end Scale

/-- Both counts at fixed leaf count have logarithm equal to r log r up to linear error. `cor:log` -/
theorem Proof.leading_counts (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, 0 < L ∧ ∃ k : ℕ, ∀ r, k ≤ r →
      |Real.log (rigid n r) - (r : ℝ) * Real.log r| ≤ L*r ∧
      |Real.log (symmetric n r) - (r : ℝ) * Real.log r| ≤ L*r := by
  obtain ⟨B,hb,i,hi⟩ := Scale.rigid_error hn
  obtain ⟨C,hc,j,hj⟩ := Scale.steps hn
  obtain ⟨D,hd,k,hk⟩ := rigid_comparison
  let L := B + 2 * Real.log C + 2 + |Real.log D|
  have hnc := Real.log_nonneg hc
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L, hl, i+j+k+4, ?_⟩
  intro r hr
  have h₀ : 2 ≤ r := by omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h₀
  have h₁ := (hj r (by omega)).2.2
  have h₂ := (hj (r+1) (by omega)).2.2
  have h₃ : (rigid n r : ℝ) ≤ symmetric n (r+2) := by
    exact_mod_cast (le_trans (Nat.le_mul_of_pos_left (rigid n r)
      (show 0 < treeCount n r by unfold treeCount; omega)) (crossed_bound n r))
  have h₄ : (symmetric n (r+2) : ℝ) ≤ D * rigid n (r+2) := by
    have hm : symmetric n (r+2) ≤ total n (r+2) := by
      have := simple_total n (r+2)
      rw [partition] at this
      omega
    exact (Nat.cast_le.mpr hm).trans (hk n _ hn (by omega))
  have h₅ : (rigid n (r+2) : ℝ) ≤ C^2 * (((r+2 : ℕ) : ℝ))^2 * symmetric n (r+2) := by
    have hc' : 0 < C := by linarith
    calc
      _ ≤ C * ((r : ℝ)+1+1) * (C * ((r : ℝ)+1) * symmetric n (r+2)) := by
        push_cast at h₂
        exact h₂.trans (mul_le_mul_of_nonneg_left
          (h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by positivity))
      _ ≤ C * ((r : ℝ)+2) * (C * ((r : ℝ)+2) * symmetric n (r+2)) := by
        rw [show (r : ℝ)+1+1 = r+2 by ring]
        gcongr
        linarith
      _ = _ := by push_cast; ring
  obtain ⟨ha,herr⟩ := hi (r+2) (by omega)
  have hs := (hj r (by omega)).1.trans_le h₃
  have h₆ := Real.log_le_log hs h₄
  have h₇ := Real.log_le_log ha h₅
  have hc' : 0 < C := by linarith
  let m : ℝ := ((r+2 : ℕ) : ℝ)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ r+2 by omega)
  have hp : 0 < m := by linarith
  rw [Real.log_mul hd.ne' ha.ne'] at h₆
  rw [Real.log_mul (by positivity) hs.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h₇
  have hc₁ := le_mul_of_one_le_right hnc hm
  have hd₁ := le_mul_of_one_le_right (abs_nonneg (Real.log D)) hm
  have hlog := Real.log_le_sub_one_of_pos hp
  have hb₁ := (abs_le.mp herr).1
  have hb₂ := (abs_le.mp herr).2
  have hmax := le_abs_self (Real.log D)
  have hmin := abs_nonneg (Real.log D)
  unfold L
  unfold m at hc₁ hd₁ hlog hm
  exact ⟨herr.trans (by linarith), abs_le.mpr ⟨by linarith, by linarith⟩⟩

end
end FixedLeafSymmetry
