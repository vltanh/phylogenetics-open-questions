import CollisionRegularization.Noise

namespace CollisionRegularization
open scoped BigOperators
open Finset

theorem bit_compose (u v : ℝ) (a b : Bool) :
    (∑ z : Bool, bitKernel u a z * bitKernel v z b) = bitKernel (composeRate u v) a b := by
  cases a <;> cases b <;> simp [bitKernel, composeRate, Fintype.sum_bool] <;> ring

theorem terminal_compose (n : ℕ) (u v : Fin n → ℝ) (x y : Character n) :
    (∑ z, terminalKernel n u x z * terminalKernel n v z y) =
      terminalKernel n (fun i => composeRate (u i) (v i)) x y := by
  calc
    _ = ∑ z : Character n, ∏ i, bitKernel (u i) (x i) (z i) *
          bitKernel (v i) (z i) (y i) := by
      simp only [terminalKernel, prod_mul_distrib]
    _ = ∏ i, ∑ z : Bool, bitKernel (u i) (x i) z * bitKernel (v i) z (y i) :=
      (Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
        bitKernel (u i) (x i) b * bitKernel (v i) b (y i))).symm
    _ = _ := by simp only [bit_compose, terminalKernel]

theorem leaf_compose (n : ℕ) (u v : Fin n → ℝ) (core : Character n → ℝ) :
    leafLaw n v (leafLaw n u core) =
      leafLaw n (fun i => composeRate (u i) (v i)) core := by
  funext y
  calc
    _ = ∑ x, core x * ∑ z, terminalKernel n u x z * terminalKernel n v z y := by
      simp only [leafLaw, push, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ = _ := by simp only [terminal_compose, leafLaw, push]

theorem noise_terminal (n : ℕ) (s : ℝ) :
    noiseKernel n s = terminalKernel n (fun _ => Real.sin s ^ 2) := by
  funext x y
  unfold noiseKernel noiseAmplitude terminalKernel
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  unfold bitAmplitude bitKernel
  split_ifs
  · nlinarith [Real.sin_sq_add_cos_sq s]
  · rfl

theorem regularize_leafLaw (n : ℕ) (s : ℝ) (u : Fin n → ℝ)
    (core : Character n → ℝ) :
    regularize n s (leafLaw n u core) =
      leafLaw n (fun i => composeRate (u i) (Real.sin s ^ 2)) core := by
  rw [regularize, noise_terminal]
  exact leaf_compose n u (fun _ => Real.sin s ^ 2) core

theorem composeRate_valid (u v : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    0 ≤ composeRate u v ∧ composeRate u v ≤ 1 / 2 := by
  have hp := mul_nonneg (show 0 ≤ 1 - 2 * u by linarith)
    (show 0 ≤ 1 - 2 * v by linarith)
  have hq := mul_nonneg hu0 (show 0 ≤ 1 - v by linarith)
  have hr := mul_nonneg hv0 (show 0 ≤ 1 - u by linarith)
  unfold composeRate
  constructor <;> nlinarith

theorem angle_rate_valid (s : ℝ) (hs : Angle s) :
    0 ≤ Real.sin s ^ 2 ∧ Real.sin s ^ 2 ≤ 1 / 2 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h := bit_floor s hs false false
  simp only [bitAmplitude, if_true] at h
  nlinarith [Real.sin_sq_add_cos_sq s]

theorem regularize_rates_valid (n : ℕ) (s : ℝ) (hs : Angle s)
    (u : Fin n → ℝ) (hu : ValidRates n u) :
    ValidRates n (fun i => composeRate (u i) (Real.sin s ^ 2)) := by
  intro i
  exact composeRate_valid _ _ (hu i).1 (hu i).2 (angle_rate_valid s hs).1
    (angle_rate_valid s hs).2

/-- All terminal-edge models, including every fixed or varying CFN internal
    topology class, are preserved with the internal joint law unchanged. -/
theorem regularize_preserves_leafModel (n : ℕ) (s : ℝ) (hs : Angle s)
    (C : Set (Character n → ℝ)) (p : Character n → ℝ) (hp : LeafModel n C p) :
    LeafModel n C (regularize n s p) := by
  obtain ⟨core, hc, u, hu, rfl⟩ := hp
  refine ⟨core, hc, fun i => composeRate (u i) (Real.sin s ^ 2),
    regularize_rates_valid n s hs u hu, ?_⟩
  exact regularize_leafLaw n s u core

end CollisionRegularization
