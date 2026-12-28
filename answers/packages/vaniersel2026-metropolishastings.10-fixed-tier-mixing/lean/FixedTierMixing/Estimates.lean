module

public import FixedTierMixing.Defs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*}

/-- `lem:baseline` -/
theorem metropolis_weight_symmetric (adjacent : V → V → Prop)
    (degree : V → ℕ) (hsym : ∀ x y, adjacent x y ↔ adjacent y x) :
    ∀ x y, offDiagWeight adjacent degree x y = offDiagWeight adjacent degree y x := by
  intro x y
  simp only [offDiagWeight,hsym x y,max_comm (degree x : ℝ) (degree y)]

/-- `lem:baseline` -/
theorem degree_ball_bound [DecidableEq V] (neighbors : V → Finset V) (degree L : ℕ)
    (hdegree : ∀ x, (neighbors x).card ≤ degree) (x : V) :
    (ball neighbors L x).card ≤ ballBound degree L := by
  induction L generalizing x with
  | zero => simp [ball,ballBound]
  | succ l ih =>
    have h := sum_le_card_nsmul (neighbors x) (fun u => (ball neighbors l u).card)
      (ballBound degree l) (fun u _ => ih u)
    rw [smul_eq_mul] at h
    rw [ball,show ballBound degree (l+1) = degree * ballBound degree l + 1 from geom_sum_succ]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right _ (hdegree x)))) 1)

/-- `lem:baseline` -/
theorem path_energy (L : ℕ) (f : Fin (L + 1) → ℝ) :
    (f (Fin.last L) - f 0) ^ 2 ≤
      (L : ℝ) * ∑ i : Fin L, (f i.succ - f i.castSucc) ^ 2 := by
  have h : (∑ i : Fin L, (f i.succ - f i.castSucc)) = f (Fin.last L) - f 0 := by
    rw [sum_sub_distrib]
    linarith [Fin.sum_univ_castSucc f,Fin.sum_univ_succ f]
  rw [← h]
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin L => (1 : ℝ))
    (fun i => f i.succ - f i.castSucc)

/-- `lem:baseline` -/
theorem root_transport_congestion (n : ℕ) (hn : 2 ≤ n) :
    ((2 * (n : ℝ) - 3) ^ 2 / (((n : ℝ) + 1) * (2 * (n : ℝ) - 3))) *
      (2 * (n : ℝ) - 3) ≤ 4 * ((n : ℝ) + 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 < 2 * (n : ℝ) - 3 := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he : (2 * (n : ℝ) - 3)^2 ≤ 4 * ((n : ℝ) + 1) * ((n : ℝ) + 1) := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right he h.le]

/-- `lem:comparison` -/
theorem master_variance_comparison (N T D deg L n constant inverseGap : ℝ)
    (variance route treeVariance treeEnergy masterEnergy : ℝ)
    (hN : 0 < N) (hT : 0 < T) (hD : 0 ≤ D) (hgap : 0 ≤ inverseGap)
    (hvariance : variance ≤ 2 * route + 2 * (D * T / N) * treeVariance)
    (hroute : route ≤ 4 * L * D * deg * masterEnergy)
    (htree : treeVariance ≤ inverseGap * treeEnergy)
    (henergy : treeEnergy ≤ constant * (N / T) * deg * (n + 1) * masterEnergy) :
    variance ≤ (8 * L + 2 * constant * (n + 1) * inverseGap) *
      D * deg * masterEnergy := by
  have w : 0 ≤ D * T / N := by positivity
  have h := htree.trans (mul_le_mul_of_nonneg_left henergy hgap)
  calc
    _ ≤ 2 * (4 * L * D * deg * masterEnergy) +
        2 * (D * T / N) * (inverseGap *
          (constant * (N / T) * deg * (n + 1) * masterEnergy)) := by
      apply hvariance.trans
      gcongr
    _ = _ := by field_simp; ring

/-- `thm:trace` -/
theorem simple_tier_density (trees simple master D : ℕ)
    (hmaster : 0 < master) (hD : 0 < D)
    (hinject : trees ≤ simple) (hfibers : master ≤ D * trees) :
    1 / (D : ℝ) ≤ (simple : ℝ) / (master : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hfibers.trans (Nat.mul_le_mul_left D hinject)

/-- `thm:trace` -/
theorem trace_gap_comparison (p gap masterVar traceVar masterEnergy traceEnergy : ℝ)
    (hp : 0 < p) (hgap : 0 ≤ gap)
    (hvariance : p * traceVar ≤ masterVar)
    (hmaster : gap * masterVar ≤ masterEnergy)
    (henergy : masterEnergy = p * traceEnergy) :
    gap * traceVar ≤ traceEnergy := by
  have h := (mul_le_mul_of_nonneg_left hvariance hgap).trans (hmaster.trans henergy.le)
  exact le_of_mul_le_mul_left (by rwa [mul_left_comm] at h) hp

end FixedTierMixing.Proof
