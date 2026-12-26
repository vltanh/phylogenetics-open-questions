import SplitCollapse.Spectral
import SplitCollapse.JukesCantor

namespace SplitCollapse
open scoped BigOperators
noncomputable section

theorem pair_collision_bound {I L Ω : Type*} [Fintype L] [DecidableEq L]
    [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (X : Ω → I → L → DNA) (θ : L → ℝ)
    (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1) (i j : I)
    (hpair : HasAncestralPairLaw μ X θ i j) (b : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    eventMass μ (fun ω => b ≤ (agreement (X ω i) (X ω j)).card) ≤
      momentCap θ z / z ^ b := by
  have hz0 : 0 ≤ z := le_trans zero_le_one hz
  have hzp : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hM := finite_markov μ
    (fun ω => z ^ (agreement (X ω i) (X ω j)).card) hμ
    (fun _ => pow_nonneg hz0 _) (z ^ b) (pow_pos hzp _)
    (fun ω => b ≤ (agreement (X ω i) (X ω j)).card)
    (fun ω h => pow_le_pow_right₀ hz h)
  exact hM.trans (div_le_div_of_nonneg_right
    (ancestral_pair_moment_bound μ X θ h0 h1 i j hpair z hz)
    (pow_nonneg hz0 _))

theorem simultaneous_collision_bound {I L Ω : Type*} [Fintype I] [LinearOrder I]
    [Fintype L] [DecidableEq L] [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → I → L → DNA)
    (θ : L → ℝ) (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1)
    (hpairs : ∀ i j, i ≠ j → HasAncestralPairLaw μ X θ i j)
    (b : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    eventMass μ (fun ω => ¬ Separated (X ω) b) ≤
      ((Fintype.card I).choose 2 : ℝ) * (momentCap θ z / z ^ b) := by
  classical
  have hsub : ∀ ω, ¬ Separated (X ω) b → ∃ ij ∈ orderedPairs (I := I),
      b ≤ (agreement (X ω ij.1) (X ω ij.2)).card := by
    intro ω h
    simpa only [separation_iff_no_ordered_collision, not_forall, exists_prop, not_lt] using h
  have hmass := event_mass_mono μ hμ _ _ hsub
  have hU := finite_union_uniform μ hμ (orderedPairs (I := I))
    (fun ij ω => b ≤ (agreement (X ω ij.1) (X ω ij.2)).card)
    (momentCap θ z / z ^ b) (fun ij hij =>
      pair_collision_bound μ hμ X θ h0 h1 ij.1 ij.2
        (hpairs _ _ (ne_of_lt (Finset.mem_filter.mp hij).2)) b z hz)
  simpa [ordered_pairs_card] using hmass.trans hU

theorem separation_probability {I L Ω : Type*} [Fintype I] [LinearOrder I]
    [Fintype L] [DecidableEq L] [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμsum : ∑ ω, μ ω = 1)
    (X : Ω → I → L → DNA) (θ : L → ℝ)
    (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1)
    (hpairs : ∀ i j, i ≠ j → HasAncestralPairLaw μ X θ i j)
    (b : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    eventMass μ (fun ω => Separated (X ω) b) ≥
      1 - ((Fintype.card I).choose 2 : ℝ) * (momentCap θ z / z ^ b) := by
  have hb := simultaneous_collision_bound μ hμ X θ h0 h1 hpairs b z hz
  have hc := event_complement μ (fun ω => Separated (X ω) b)
  rw [hμsum] at hc
  linarith

theorem simultaneous_score_atom {I L Ω : Type*} [Fintype I] [LinearOrder I]
    [Fintype L] [DecidableEq L] [Fintype Ω]
    (hI : 0 < Fintype.card I) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hμsum : ∑ ω, μ ω = 1) (X : Ω → I → L → DNA) (θ : L → ℝ)
    (h0 : ∀ l, 0 ≤ θ l) (h1 : ∀ l, θ l ≤ 1)
    (hpairs : ∀ i j, i ≠ j → HasAncestralPairLaw μ X θ i j)
    (b k : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    eventMass μ (fun ω => ∀ A : Finset L, b ≤ A.card → b ≤ Aᶜ.card →
      scoreSq k (observedMatrix (sideRows (X ω) A) (sideRows (X ω) Aᶜ)
        (fun _ : I => (1 : ℝ))) =
        1 - ((min k (Fintype.card I) : ℕ) : ℝ) / Fintype.card I) ≥
      1 - ((Fintype.card I).choose 2 : ℝ) * (momentCap θ z / z ^ b) := by
  have hm := event_mass_mono μ hμ (fun ω => Separated (X ω) b)
    (fun ω => ∀ A : Finset L, b ≤ A.card → b ≤ Aᶜ.card →
      scoreSq k (observedMatrix (sideRows (X ω) A) (sideRows (X ω) Aᶜ)
        (fun _ : I => (1 : ℝ))) =
        1 - ((min k (Fintype.card I) : ℕ) : ℝ) / Fintype.card I) (by
      intro ω hω A hA hB
      rw [simultaneous_weighted_scores (X ω) b hω _ k A hA hB, unit_weight_score hI])
  exact le_trans (separation_probability μ hμ hμsum X θ h0 h1 hpairs b z hz) hm

theorem rational_balanced_ratio (m : ℕ) :
    (4 / 3 : ℝ) ^ (2 * m) / 2 ^ m = (8 / 9 : ℝ) ^ m := by
  rw [pow_mul, ← div_pow]
  congr 1
  norm_num

theorem homogeneous_balanced_ratio (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (m : ℕ) :
    (1 + ((1 - c) / c - 1) * c) ^ (2 * m) / ((1 - c) / c) ^ m =
      (4 * c * (1 - c)) ^ m := by
  rw [pow_mul, ← div_pow]
  congr 1
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hc10 : 1 - c ≠ 0 := ne_of_gt (sub_pos.mpr hc1)
  field_simp [hc0, hc10] <;> ring

theorem rational_balanced_separation {I L Ω : Type*} [Fintype I] [LinearOrder I]
    [Fintype L] [DecidableEq L] [Fintype Ω] (m : ℕ) (hL : Fintype.card L = 2 * m)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hμsum : ∑ ω, μ ω = 1)
    (X : Ω → I → L → DNA)
    (hpairs : ∀ i j, i ≠ j → HasAncestralPairLaw μ X (fun _ => 1 / 3) i j) :
    eventMass μ (fun ω => Separated (X ω) m) ≥
      1 - ((Fintype.card I).choose 2 : ℝ) * (8 / 9 : ℝ) ^ m := by
  have hh := separation_probability μ hμ hμsum X (fun _ => 1 / 3)
    (fun _ => by norm_num) (fun _ => by norm_num) hpairs m 2 (by norm_num)
  have hc : momentCap (fun _ : L => (1 / 3 : ℝ)) 2 = (4 / 3 : ℝ) ^ (2 * m) := by
    norm_num [momentCap, collisionCap, hL]
    rw [← div_pow]
  rw [hc, rational_balanced_ratio] at hh
  exact hh

theorem two_hypothesis_necessary (success δ : ℝ)
    (hbound : success ≤ δ + (1 - δ) / 2) (hsuccess : 2 / 3 ≤ success) :
    (1 / 3 : ℝ) ≤ δ := by linarith

theorem exponential_sample_lower_bound (N m : ℕ)
    (hnecessary : (1 / 3 : ℝ) ≤ (N.choose 2 : ℝ) * (8 / 9 : ℝ) ^ m) :
    (2 / 3 : ℝ) * (9 / 8 : ℝ) ^ m ≤ (N : ℝ) ^ 2 := by
  have hi : (0 : ℝ) ≤ (9 / 8 : ℝ) ^ m := by positivity
  have hm : (1 / 3 : ℝ) * (9 / 8 : ℝ) ^ m ≤ (N.choose 2 : ℝ) := by
    calc
      (1 / 3 : ℝ) * (9 / 8 : ℝ) ^ m ≤
          ((N.choose 2 : ℝ) * (8 / 9 : ℝ) ^ m) * (9 / 8 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hnecessary hi
      _ = (N.choose 2 : ℝ) := by rw [mul_assoc, ← mul_pow]; norm_num
  rw [Nat.cast_choose_two ℝ N] at hm
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

end
end SplitCollapse
