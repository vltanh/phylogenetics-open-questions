module

public import RateMoment.Masks

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace RateMoment

open Filter Topology

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem adjusted_mean (d : ℕ) (δ : ℝ) (u v : J → ℝ) (h : ℝ → ℝ) :
    average (adjusted d δ u v) (gridRate δ) h =
      average (flat (I := Axes d J)) (gridRate δ) h +
      ∑ j, (laplace (flat (I := Axes d J)) (gridRate δ) (u j) -
           laplace (flat (I := Axes d J)) (gridRate δ) (v j)) /
        response d δ v j * average (contrastWeight d δ v j) (gridRate δ) h := by
  simp only [average, adjusted, add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Axes d J → Bool)) (t := Finset.univ (α := J))]

theorem adjusted_moment (d : ℕ) (δ : ℝ) (u v : J → ℝ) :
    sameMoments d (flat (I := Axes d J)) (gridRate δ) (adjusted d δ u v) (gridRate δ) := by
  intro n hn
  unfold moment
  rw [adjusted_mean]
  have hz (j : J) : average (contrastWeight d δ v j) (gridRate δ) (fun x => x^n) = 0 :=
    signed_moment _ _ _ hn
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem adjusted_transform (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (u v : J → ℝ)
    (hn : ∀ j, response d δ v j ≠ 0) (i : J) :
    laplace (adjusted d δ u v) (gridRate δ) (v i) =
      laplace (flat (I := Axes d J)) (gridRate δ) (u i) := by
  unfold laplace
  rw [adjusted_mean, Finset.sum_eq_single i]
  · unfold response at *
    unfold laplace at *
    rw [div_mul_cancel₀ _ (hn i)]
    ring
  · intro j _ hij
    have hz := response_off d hδ v (Ne.symm hij)
    unfold laplace at hz
    rw [hz, mul_zero]
  · simp

theorem contrast_continuous (d : ℕ) (δ : ℝ) (j : J) (b : Axes d J → Bool) :
    Continuous (fun v : J → ℝ => contrastWeight d δ v j b) := by
  unfold contrastWeight signed
  apply continuous_finsetProd
  intro i _
  have h : Continuous (fun v : J → ℝ => omitNode d v j i) := by
    rcases i with i|i
    · exact continuous_const
    · by_cases hi : i = j
      · simp [omitNode, hi]
        exact continuous_const
      · simpa [omitNode,hi] using (continuous_apply (A := fun _ : J => ℝ) i)
  unfold signWeight
  cases hb : b i
  · exact ((h.neg.mul continuous_const).rexp).neg
  · exact (h.neg.mul continuous_const).rexp

theorem response_continuous (d : ℕ) (δ : ℝ) (j : J) :
    Continuous (fun v : J → ℝ => response d δ v j) := by
  unfold response laplace average
  apply continuous_finsetSum
  intro b _
  exact (contrast_continuous d δ j b).mul
    (((continuous_apply j).neg.mul continuous_const).rexp)

theorem adjusted_continuous (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (u : J → ℝ)
    (hu : ∀ j, 0 < u j) (hi : Function.Injective u) (b : Axes d J → Bool) :
    ContinuousAt (fun v => adjusted d δ u v b) u := by
  unfold adjusted
  apply ContinuousAt.add continuousAt_const
  apply tendsto_finsetSum
  intro j _
  have he : Continuous (fun v : J → ℝ => laplace (flat (I := Axes d J)) (gridRate δ) (v j)) := by
    unfold laplace average
    apply continuous_finsetSum
    intro s _
    exact continuous_const.mul (((continuous_apply j).neg.mul continuous_const).rexp)
  exact ((continuousAt_const.sub he.continuousAt).div
    (response_continuous d δ j).continuousAt (response_nonzero d hδ u hu hi j)).mul
      (contrast_continuous d δ j b).continuousAt

theorem nearby_positive (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (u : J → ℝ)
    (hu : ∀ j, 0 < u j) (hi : Function.Injective u) :
    ∀ᶠ v in 𝓝 u, (∀ j, response d δ v j ≠ 0) ∧ ∀ b, 0 < adjusted d δ u v b := by
  apply Filter.Eventually.and
  · exact eventually_all.mpr fun j => (response_continuous d δ j).continuousAt.eventually_ne
      (response_nonzero d hδ u hu hi j)
  · apply eventually_all.mpr
    intro b
    apply ContinuousAt.eventually_lt continuousAt_const (adjusted_continuous d hδ u hu hi b)
    simpa [adjusted] using (flat_positive b)

theorem adjusted_law (d : ℕ) (hd : 1 ≤ d) {M δ : ℝ} (hδ : 0 < δ)
    (hu : δ < 1) (hM : (1+δ)^2 < M) (u v : J → ℝ)
    (hp : ∀ b, 0 < adjusted d δ u v b) :
    ∃ ν : RateLaw (Axes d J → Bool), ν.weight = adjusted d δ u v ∧ ν.rate = gridRate δ ∧
        Positive ν ∧ secondMoment ν < M := by
  have h := adjusted_moment d δ u v
  apply grid_law hδ hu hM _ hp
  · simpa [moment,average,flat_total] using (h 0 (Nat.zero_le _)).symm
  · simpa [moment,average,flat_mean] using (h 1 hd).symm

end RateMoment
