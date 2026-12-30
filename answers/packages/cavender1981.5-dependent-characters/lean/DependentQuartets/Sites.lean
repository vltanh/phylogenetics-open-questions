module
public import DependentQuartets.Cube
public import DependentQuartets.Patterns
public import DependentQuartets.Arithmetic
@[expose] public noncomputable section
namespace DependentQuartets

set_option maxHeartbeats 2000000 in
theorem wrong_affine (p : ℝ) (e : Fin 5 → ℝ) (i : Fin 5) :
    eventMass (quartet p e) wrong =
      (1-e i)*eventMass (quartet p (Function.update e i 0)) wrong +
      e i*eventMass (quartet p (Function.update e i 1)) wrong := by
  fin_cases i <;>
    norm_num [eventMass, sum_patterns, quartet, kernel, twoState, wrong, evidence,
      Fintype.sum_bool,Function.update_apply] <;> ring

set_option maxHeartbeats 2000000 in
theorem varies_affine (p : ℝ) (e : Fin 5 → ℝ) (i : Fin 5) :
    eventMass (quartet p e) varies =
      (1-e i)*eventMass (quartet p (Function.update e i 0)) varies +
      e i*eventMass (quartet p (Function.update e i 1)) varies := by
  fin_cases i <;>
    norm_num [eventMass, sum_patterns, quartet, kernel, twoState, varies,
      Fintype.sum_bool,Function.update_apply,Fin.exists_fin_succ] <;> ring

set_option maxHeartbeats 2000000 in
theorem site_corner_bounds (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Fin 5 → ℝ)
    (he : ∀ i, e i = 0 ∨ e i = 1) :
    eventMass (quartet p e) wrong ≤ p*(1-p) ∧
    3*eventMass (quartet p e) wrong ≤ eventMass (quartet p e) varies := by
  have hu : 0 ≤ p*(1-p) := mul_nonneg hp.1 (by linarith [hp.2])
  have h4 := four_component_bounds (p*(1-p)) hu (variance_cap p)
  rcases he 0 with h0|h0 <;> rcases he 1 with h1|h1 <;>
    rcases he 2 with h2|h2 <;> rcases he 3 with h3|h3 <;> rcases he 4 with h4'|h4' <;>
    norm_num [eventMass,sum_patterns,quartet,kernel,twoState,wrong,evidence,varies,
      Fintype.sum_bool,Fin.exists_fin_succ,h0,h1,h2,h3,h4'] <;>
    (try constructor) <;> nlinarith

theorem actual_site_bounds (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (e : Fin 5 → ℝ)
    (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) :
    eventMass (quartet p e) wrong ≤ p*(1-p) ∧
    3*eventMass (quartet p e) wrong ≤ eventMass (quartet p e) varies := by
  constructor
  · have h := cube_nonneg (fun z => p*(1-p)-eventMass (quartet p z) wrong) (by
      intro z i
      rw [wrong_affine p z i]
      ring) (by
      intro z hz
      exact sub_nonneg.mpr (site_corner_bounds p hp z hz).1) e he
    exact sub_nonneg.mp h
  · have h := cube_nonneg (fun z => eventMass (quartet p z) varies-3*eventMass (quartet p z) wrong) (by
      intro z i
      rw [wrong_affine p z i,varies_affine p z i]
      ring) (by
      intro z hz
      exact sub_nonneg.mpr (site_corner_bounds p hp z hz).2) e he
    exact sub_nonneg.mp h
end DependentQuartets
