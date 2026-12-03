module

public import HybridConsistency.Defs

@[expose] public section
namespace HybridConsistency

theorem three_lineage_laplace (k : ℝ) (hk : 0 < k) :
    threeLap k = 1 / k := by
  unfold threeLap
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hkp : k + 2 ≠ 0 := ne_of_gt (by linarith : 0 < k + 2)
  field_simp
  <;> ring

theorem four_lineage_laplace (k : ℝ) (hk : 0 < k) :
    fourLap k = 3 / (k * (k + 2)) := by
  unfold fourLap
  rw [three_lineage_laplace k hk]
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hkp : k + 2 ≠ 0 := ne_of_gt (by linarith : 0 < k + 2)
  have hkp2 : 2 * k + 4 ≠ 0 := ne_of_gt (by linarith : 0 < 2 * k + 4)
  field_simp
  <;> ring

theorem balanced_history_formula (k u v : ℝ) (hk : 0 < k) :
    balancedTrue k u v = signalMass k (u * v) + discordantMass k (u * v) ∧
    balancedAlt k u v = discordantMass k (u * v) := by
  unfold balancedTrue balancedAlt pairLap signalMass discordantMass
  rw [three_lineage_laplace k hk, four_lineage_laplace k hk]
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hkp : k + 2 ≠ 0 := ne_of_gt (by linarith : 0 < k + 2)
  constructor <;> field_simp <;> ring

theorem caterpillar_history_formula (k u v : ℝ) (hk : 0 < k) :
    caterpillarTrue k u v = signalMass k u + discordantMass k u ∧
    caterpillarAlt k u v = discordantMass k u := by
  unfold caterpillarTrue caterpillarAlt pairLap signalMass discordantMass
  rw [three_lineage_laplace k hk, four_lineage_laplace k hk]
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hkp : k + 2 ≠ 0 := ne_of_gt (by linarith : 0 < k + 2)
  constructor <;> field_simp <;> ring

theorem mass_positive (k z : ℝ) (hk : 0 < k) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < discordantMass k z ∧ 0 ≤ signalMass k z ∧ 0 < totalMass k z := by
  have hB : 0 < discordantMass k z := by
    unfold discordantMass
    exact div_pos hz (mul_pos hk (by linarith))
  have hC : 0 ≤ signalMass k z := by
    unfold signalMass
    exact div_nonneg (sub_nonneg.mpr hz1) (sq_nonneg k)
  refine ⟨hB, hC, ?_⟩
  unfold totalMass
  linarith

theorem normalized_mass_formula (k z g : ℝ) (hZ : totalMass k z ≠ 0) :
    masses k z g = fun i =>
      (g * totalMass k z) * mscMasses (signalMass k z / totalMass k z) i := by
  funext i
  fin_cases i <;>
    simp [masses, mscMasses]
    <;> unfold totalMass at hZ ⊢
    <;> rw [show signalMass k z + 3 * discordantMass k z =
      signalMass k z + discordantMass k z * 3 by ring] at hZ
    <;> field_simp [hZ] <;> ring

end HybridConsistency
