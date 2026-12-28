module

public import StarStickiness.Moments

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

open MeasureTheory

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem Proofs.exchangeable_cut (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ))
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y) (hr : Integrable Radius law)
    (w : Finset (LeafPair X)) (he : w.Nonempty) (hf : w ≠ univ) :
    (∫ y, Radius y ∂law) / ((Fintype.card X).choose 2 : ℝ) ≤ expectedSlope law w := by
  have := inhabited_pairs hn
  let N : ℝ := Fintype.card (Equiv.Perm X)
  let M : ℝ := Fintype.card (LeafPair X)
  obtain ⟨hi',heq⟩ := orbit_integral law hperm _ (integral_cut law hr w)
  have hb : (fun y => N * Radius y / M) ≤ᵐ[law]
      (fun y => ∑ p : Equiv.Perm X, cutValue w (relabel p y)) := by
    filter_upwards [hu] with y hy
    simpa only [cutValue,SampleSlope,one_mul] using orbit_slope w he hf y hy
  have h := integral_mono_ae ((hr.const_mul N).div_const M) hi' hb
  rw [integral_div,integral_const_mul,heq,mul_div_assoc] at h
  rw [← pair_count]
  exact le_of_mul_le_mul_left h (show 0 < N by unfold N; positivity)

theorem Proofs.exchangeable_sharp_margin (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : LeafPair X → ℝ) :
    PopulationLoss law 0 + 2 * (∫ y, Radius y ∂law) * Radius u /
      ((Fintype.card X).choose 2 : ℝ) ≤ PopulationLoss law u := by
  have := inhabited_pairs hn
  let N : ℝ := Fintype.card (Equiv.Perm X)
  let M : ℝ := Fintype.card (LeafPair X)
  have hr := integral_radius law h2
  obtain ⟨hi',heq⟩ := orbit_integral law hperm _ (integral_square law h2 u)
  have hleft : Integrable (fun y => N * Radius y ^ 2 + 2 * (N * Radius y / M) * Radius u) law :=
    (h2.const_mul N).add (((hr.const_mul N).div_const M).const_mul 2 |>.mul_const (Radius u))
  have hb := integral_mono_ae hleft hi' (hu.mono fun y hy => orbit_margin y hy u)
  rw [integral_add (h2.const_mul N)
      (((hr.const_mul N).div_const M).const_mul 2 |>.mul_const (Radius u)),
    integral_const_mul, integral_mul_const, integral_const_mul,integral_div,integral_const_mul,
    heq] at hb
  rw [population_zero,← pair_count]
  apply (mul_le_mul_iff_right₀ (show 0 < N by unfold N; positivity)).mp
  change N * ((∫ y, Radius y ^ 2 ∂law) + 2 * (∫ y, Radius y ∂law) * Radius u / M) ≤
    N * ∫ y, squareAt u y ∂law
  change _ ≤ N * ∫ y, squareAt u y ∂law at hb
  rw [← show N * (∫ y, Radius y ^ 2 ∂law) + 2 * (N * (∫ y, Radius y ∂law) / M) * Radius u =
    N * ((∫ y, Radius y ^ 2 ∂law) + 2 * (∫ y, Radius y ∂law) * Radius u / M) by ring]
  exact hb

theorem Proofs.exchangeable_ambient_star_margin
    (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (hR : 0 < ∫ y, Radius y ∂law) (u : LeafPair X → ℝ) :
    PopulationLoss law 0 +
        (∫ y, Radius y ∂law) * Radius u / ((Fintype.card X).choose 2 : ℝ) ≤
      PopulationLoss law u := by
  have := inhabited_pairs hn
  have h0 := Proofs.exchangeable_sharp_margin hn law hperm hu h2 u
  have h : 0 ≤ (∫ y, Radius y ∂law) * Radius u / ((Fintype.card X).choose 2 : ℝ) :=
    div_nonneg (mul_nonneg hR.le (radius_nn u)) (Nat.cast_nonneg _)
  rw [mul_assoc 2, mul_div_assoc] at h0
  exact le_trans (add_le_add_right (le_mul_of_one_le_left h (by norm_num : (1 : ℝ) ≤ 2)) _) h0

theorem all_star_loss {E : Type*} [Fintype E] [Nonempty E]
    (law : Measure (E → ℝ)) [IsProbabilityMeasure law] (h : ∀ᵐ y ∂law, Radius y = 0)
    (u : E → ℝ) : PopulationLoss law u = Radius u ^ 2 := by
  calc
    _ = ∫ _ : E → ℝ, Radius u ^ 2 ∂law :=
      integral_congr_ae (h.mono fun _ hy => congrArg (· ^ 2) (distance_to_star hy u))
    _ = _ := by simp

theorem Proofs.population_unique (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law) (u : LeafPair X → ℝ)
    (hr : 0 < Radius u) : PopulationLoss law 0 < PopulationLoss law u := by
  have := inhabited_pairs hn
  rcases (integral_nonneg (μ := law) (show 0 ≤ Radius from fun y => radius_nn y)).eq_or_lt with hz|hp
  · have ha : ∀ᵐ y ∂law, Radius y = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall radius_nn)
        (integral_radius law h2)).mp hz.symm
    have hzero : Radius (0 : LeafPair X → ℝ) = 0 := by
      obtain ⟨a,b,he⟩ := radius_attained (0 : LeafPair X → ℝ)
      simpa using he
    rw [all_star_loss law ha,all_star_loss law ha,hzero]
    exact pow_lt_pow_left₀ hr le_rfl (by decide)
  have hm : 0 < ((Fintype.card X).choose 2 : ℝ) := by
    rw [← pair_count]
    positivity
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity))
    (Proofs.exchangeable_sharp_margin hn law hperm hu h2 u)

end StarStickinessDraft
