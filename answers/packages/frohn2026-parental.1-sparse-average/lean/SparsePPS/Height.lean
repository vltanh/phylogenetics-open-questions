module

public import SparsePPS.Drift

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace BirthDeath

variable {j m n H : ℕ}

lemma iter (n m j H : ℕ) (x : Fin j → ℕ) :
    m+j ≤ n → attempt reward m j H x ≤ reward H +
      ((2*m+j : ℕ) : ℚ) * ((n : ℚ)*(n+3)) * potential x := by
  intro hm
  have hp := pot_nonneg x
  have hr : 0 ≤ reward H := pow_nonneg base_pos.le _
  cases m with
  | zero =>
    rw [attempt]
    split
    · exact le_add_of_nonneg_right (by positivity)
    positivity
  | succ m =>
    cases j with
    | zero =>
      rw [attempt]
      positivity
    | succ j =>
      rw [attempt]
      let a := ((2*(m+1)+j : ℕ) : ℚ) * ((n : ℚ)*(n+3))
      have h₁ (i : Fin (j+1)) : attempt reward m (j+2) (max H (x i+1)) (splitTip x i) ≤
          reward (max H (x i+1)) + a * potential (splitTip x i) := by
        unfold a
        rw [show 2*(m+1)+j = 2*m+(j+2) by omega]
        exact iter n m (j+2) _ _ (by omega)
      have h₂ (i : Fin (j+1)) : attempt reward (m+1) j H (killTip x i) ≤
          reward H + a * potential (killTip x i) := iter n (m+1) j H _ (by omega)
      refine (event_mono h₁ h₂).trans ?_
      rw [event_add, event_smul]
      refine (add_le_add (growth x (H := H) (n := n) (by omega))
        (mul_le_mul_of_nonneg_left (decrease x) (show 0 ≤ a by unfold a; positivity))).trans_eq ?_
      unfold a
      push_cast
      ring
termination_by 2*m+j

lemma height_linear (h B : ℕ) :
    (h : ℚ) ≤ B * (1 : ℚ) + (16 / base^B) * reward h := by
  have hp : 0 < base := base_pos
  rcases le_total h B with hle|hle
  · have hh : (h : ℚ) ≤ B := by exact_mod_cast hle
    unfold reward
    exact le_trans (by simpa using hh : (h : ℚ) ≤ B*1) (le_add_of_nonneg_right (by positivity))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  have he := one_add_mul_le_pow (a := (1/16 : ℚ)) (by norm_num) k
  have he' : (1 + (k : ℚ)*(1/16)) ≤ base^k := by convert he using 1; norm_num [base]
  unfold reward
  rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero B hp.ne')]
  push_cast
  linarith

end BirthDeath

open BirthDeath in
theorem height_moment (n : ℕ) (hn : 4 ≤ n) :
    experiment n (fun h => (17/16 : ℚ)^h) ≤ 1+(n : ℚ)^3 := by
  have he := iter n (n-1) 1 0 (fun _ => 0) (by omega)
  refine he.trans ?_
  simp only [reward, potential, living, pow_zero, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h : (4 : ℚ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  nlinarith [show 0 ≤ (n : ℚ)^2 * (n-4) by
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)]

open BirthDeath in
theorem accepted_height (n B : ℕ) (hn : 4 ≤ n)
    (hB : 1+(n : ℚ)^3 ≤ (17/16 : ℚ)^B) :
    experiment n (fun h => (h : ℚ)) / experiment n (fun _ => 1) ≤ (B : ℚ) + 72 := by
  have h := attempt_mono (fun t => (t : ℚ)) (fun t => B*(1 : ℚ)+(16/base^B)*reward t)
    (fun t => height_linear t B) (n-1) 1 0 (fun _ => 0)
  rw [attempt_linear (fun _ => 1) reward B (16/base^B)] at h
  have p := acceptance_probability n hn
  have hp : 0 < experiment n (fun _ => 1) := by linarith
  have hq : 0 < base := base_pos
  have hm : experiment n reward ≤ base ^ B := (height_moment n hn).trans hB
  have hv := mul_le_mul_of_nonneg_left hm (show 0 ≤ 16 / base^B by positivity)
  rw [div_mul_cancel₀ _ (pow_ne_zero B hq.ne')] at hv
  apply (div_le_iff₀ hp).mpr
  change experiment n (fun t => (t : ℚ)) ≤ B * experiment n (fun _ => 1) +
    16/base^B * experiment n reward at h
  linarith

end SparsePPS
