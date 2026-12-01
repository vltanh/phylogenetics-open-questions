import Steppingstone.Finite

open scoped BigOperators

namespace Steppingstone

theorem quartet_likelihood_formula (t : ℝ) :
    quartetLikelihood t = (1 - (1 - 2 * t) ^ 4) / 16 := by
  simp only [quartetLikelihood, Fintype.sum_bool, transition]
  norm_num
  ring

theorem quartet_reference_value : quartetLikelihood (1 / 4) = 15 / 256 := by
  rw [quartet_likelihood_formula]
  norm_num

/-- Every normalized likelihood in `(0,1]` has a positive-edge quartet realization. -/
theorem quartet_inverse {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) :
    0 < quartetParameter z ∧ quartetParameter z ≤ 1 / 4 ∧
      quartetLikelihood (quartetParameter z) = (15 / 256 : ℝ) * z := by
  let q : ℝ := 1 - (15 / 16 : ℝ) * z
  have hq₀ : 0 ≤ q := by dsimp [q]; linarith
  have hq₁ : q < 1 := by dsimp [q]; linarith
  have hq₂ : (1 / 16 : ℝ) ≤ q := by dsimp [q]; linarith
  let u : ℝ := Real.sqrt q
  let v : ℝ := Real.sqrt u
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hu₁ : u < 1 := (Real.sqrt_lt hq₀ (by norm_num)).mpr (by norm_num; exact hq₁)
  have hu₂ : (1 / 4 : ℝ) ≤ u :=
    (Real.le_sqrt (by norm_num) hq₀).mpr (by norm_num; exact hq₂)
  have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
  have hv₁ : v < 1 := (Real.sqrt_lt hu₀ (by norm_num)).mpr (by norm_num; exact hu₁)
  have hv₂ : (1 / 2 : ℝ) ≤ v :=
    (Real.le_sqrt (by norm_num) hu₀).mpr (by norm_num; exact hu₂)
  have huv : v ^ 2 = u := Real.sq_sqrt hu₀
  have huq : u ^ 2 = q := Real.sq_sqrt hq₀
  have hvq : v ^ 4 = q := by calc
    v ^ 4 = (v ^ 2) ^ 2 := by ring
    _ = q := by rw [huv, huq]
  have ht : quartetParameter z = (1 - v) / 2 := rfl
  refine ⟨by rw [ht]; linarith, by rw [ht]; linarith, ?_⟩
  rw [quartet_likelihood_formula, ht]
  have hcancel : 1 - 2 * ((1 - v) / 2) = v := by ring
  rw [hcancel, hvq]
  dsimp [q]
  ring

theorem quartet_at_R {R : ℝ} (hR : 0 ≤ R) :
    0 < quartetAtR R ∧ quartetAtR R ≤ 1 / 4 ∧
      quartetLikelihood (quartetAtR R) / quartetLikelihood (1 / 4) = Real.exp (-R) := by
  have h := quartet_inverse (Real.exp_pos (-R))
    (Real.exp_le_one_iff.mpr (by linarith))
  refine ⟨h.1, h.2.1, ?_⟩
  rw [quartet_reference_value]
  change quartetLikelihood (quartetParameter (Real.exp (-R))) / (15 / 256) = _
  rw [h.2.2]
  ring

/-- A proper prior with two fixed masses, on positive-edge quartet parameters,
has arbitrarily large logarithmic steppingstone bias for every finite valid ladder. -/
theorem quartet_unbounded_bias (m : ℕ) (rest : List Rung) {δ : ℝ}
    (hδ : 0 < δ) (_hsteps : ∀ s ∈ rest, 0 < s.1)
    (_hsum : δ + totalIncrement rest = 1) (B : ℝ) :
    ∃ R t : ℝ, 0 < R ∧ 0 < t ∧ t ≤ 1 / 4 ∧
      quartetLikelihood t / quartetLikelihood (1 / 4) = Real.exp (-R) ∧
      B < pathGap 0 R ((δ, m) :: rest) := by
  obtain ⟨R, hR, hB⟩ := no_uniform_finite_ladder m rest hδ B
  have hq := quartet_at_R hR.le
  exact ⟨R, quartetAtR R, hR, hq.1, hq.2.1, hq.2.2, hB⟩

end Steppingstone
