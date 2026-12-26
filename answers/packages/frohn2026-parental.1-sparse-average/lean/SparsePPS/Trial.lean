module

public import SparsePPS.Process
public import SparsePPS.Height

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

theorem valid_count (n r m a : ℕ) (hn : 8 ≤ n) (hr : 8*r ≤ n)
    (hm : n ≤ 2*m) (ha : (m-1)*(m-2*r) ≤ a) :
    (n : ℚ)*n ≤ 16*a := by
  have h₁ : n ≤ 4*(m-1) := by omega
  have h₂ : n ≤ 4*(m-2*r) := by omega
  have h : n*n ≤ 16*a := by nlinarith [Nat.mul_le_mul h₁ h₂]
  exact_mod_cast h

theorem retry_weight (total accepted tries : ℕ) (ht : 0 < total) (ha : 0 < accepted)
    (hle : accepted ≤ total) :
    let reject := 1 - (accepted : ℚ)/total
    (∑ i ∈ range tries, reject^i / total) = (1-reject^tries) / accepted ∧
      0 ≤ 1-reject^tries ∧ 1-reject^tries ≤ 1 := by
  intro reject
  have htp : 0 < (total : ℚ) := by exact_mod_cast ht
  have hap : 0 < (accepted : ℚ) := by exact_mod_cast ha
  have h₁ : 0 ≤ reject :=
    sub_nonneg.mpr ((div_le_one htp).mpr (by exact_mod_cast hle))
  have h₂ : reject ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨?_, sub_nonneg.mpr (pow_le_one₀ h₁ h₂), sub_le_self _ (pow_nonneg h₁ _)⟩
  induction tries with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    change _ = (1-reject^k * (1 - (accepted : ℚ)/total))/accepted
    field_simp
    ring

theorem pair_probability (q : ℕ) (hq : 2 ≤ q) :
    (1/2 : ℚ) ≤ 1 - 1/(q : ℚ) ∧ 1 - 1/(q : ℚ) ≤ 1 := by
  have hh : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℚ) := by linarith
  constructor
  · linarith [(div_le_iff₀ hp).mpr (show (1 : ℚ) ≤ 1/2*q by linarith)]
  exact sub_le_self _ (by positivity)

open BirthDeath in
theorem experiment_transfer (n B : ℕ) (hn : 4 ≤ n) (hB : 1+(n : ℚ)^3 ≤ (17/16 : ℚ)^B)
    (c d : ℚ) (hd : 0 ≤ d) (risk : ℕ → ℚ)
    (h : ∀ H, risk H ≤ (c+d*H)/n) :
    experiment n risk / experiment n (fun _ => 1) ≤ (c+d*((B : ℚ)+72))/n := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < experiment n (fun _ => 1) := by linarith [acceptance_probability n hn]
  have hu : experiment n risk ≤
      (c/n)*experiment n (fun _ => 1) + (d/n)*experiment n (fun h => (h : ℚ)) := by
    unfold experiment
    rw [← attempt_linear]
    exact attempt_mono _ _ (fun H => (h H).trans_eq (by ring)) _ _ _ _
  refine (div_le_div_of_nonneg_right hu hp.le).trans ?_
  have hh := mul_le_mul_of_nonneg_left (accepted_height _ _ hn hB) hd
  field_simp
  field_simp at hh
  linarith

end SparsePPS
