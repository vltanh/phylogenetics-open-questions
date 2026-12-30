module

public import FrequencyUniqueness.ClockDefs
public import FrequencyUniqueness.Consequences

public section
noncomputable section
namespace FrequencyUniqueness
open Finset MeasureTheory Filter Topology
attribute [local instance] Classical.propDecidable

theorem clock_marginals {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → Lengths n} {clock : Fin (2*n-1) → Ω → ℝ}
    (h : KingmanClocks μ T clock) : KingmanMarginals μ T := by
  have int (i : Fin (2*n-1)) (_ : i ∈ univ) :
      Integrable (fun ω => ((i.val:ℝ)+2) * clock i ω) μ := (h.finite i).const_mul _
  refine ⟨h.tree,h.measurable,?_,?_,h.consistency⟩
  · simp_rw [h.lengths]
    exact integrable_finsetSum univ int
  · simp_rw [h.lengths]
    rw [integral_finsetSum univ int]
    have harm : (harmonic (2*n-1) : ℝ) = ∑ i : Fin (2*n-1), ((i.val:ℝ)+1)⁻¹ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)⁻¹)]
      simp [harmonic]
    rw [harm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [integral_const_mul,h.mean]
    field_simp

theorem kingman_counterexample
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (T : ∀ k, Ω k → Lengths ((2*k)^2))
    (clock : ∀ k, Fin (2*(2*k)^2-1) → Ω k → ℝ)
    (h : ∀ k, 0 < k → KingmanClocks (μ k) (T k) (clock k)) :
    Tendsto (fun k : ℕ => (2*k : ℝ) * Real.log (2*k) / ((2*k)^2 : ℕ)) atTop (𝓝 0) ∧
    Tendsto (fun k => uniqueness (μ k) (T k) k k) atTop (𝓝 0) :=
  ⟨quadratic_scale.2,quadratic_nonunique μ T (fun k hk => clock_marginals (h k hk))⟩

private theorem survival {a b : ℕ} (h : a ≤ b) (f r : ℕ → ℝ)
    (step : ∀ j, a ≤ j → j < b → f j = f (j+1) * r (j+1)) :
    f a = f b * ∏ j ∈ Ioc a b, r j := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [prod_Ioc_succ_top h, ih (fun j lo hi => step j lo (by omega)),step b h (by omega)]
    ring

theorem epoch_marginal {n m : ℕ} (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 2*n)
    {P : Matrix n m → ℝ} (h : EpochTrace k P) : EpochMarginal k P := by
  obtain ⟨c,d,u,v,ne,start,soloStep,choose,sepStep,last⟩ := h
  refine ⟨c,d,ne,?_⟩
  intro i
  have us := survival hi (u i) (fun j => (1:ℝ) - 2/j)
    (fun j a b => by simpa using soloStep i j a b)
  have vs := survival lo (v i) (fun j => (1:ℝ) - 2/((j:ℝ)*(j-1)))
    (fun j a b => by simpa using sepStep i j a b)
  rw [last,vs,choose,us,start,one_mul]
  rfl

theorem mixture (θ r : ℝ) (hθ : 0 < θ) (hr : 0 < r) (j : ℕ) :
    epochProbability θ r j = r/(r+θ) * (θ/(r+θ))^j := by
  have gamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (j:ℝ)+1 by positivity) (add_pos hr hθ)
  rw [Real.Gamma_nat_eq_factorial] at gamma
  simp only [add_sub_cancel_right,Real.rpow_natCast,Real.rpow_add_one
    (by positivity : (1 : ℝ)/(r+θ) ≠ 0)] at gamma
  unfold epochProbability
  have fact (x : ℝ) :
      r * Real.exp (-(r*x)) * (Real.exp (-(θ*x)) * (θ*x)^j / j.factorial) =
      (r*θ^j/j.factorial) * (x^j * Real.exp (-((r+θ)*x))) := by
    rw [add_mul,neg_add,Real.exp_add,mul_pow]
    ring
  simp_rw [fact]
  rw [integral_const_mul,gamma]
  simp only [div_pow,one_pow]
  field_simp

theorem tilt {θ : ℝ} (hθ : 0 < θ) {N m : ℕ} {z : Counts N} (hz : z ∈ box N m) :
    likelihood θ m z = normalizer θ N m * score θ z := by
  let p := θ / (1+θ)
  have rule (i : Fin N) :
      epochProbability θ (i.val+2) (z i) =
        (((i.val:ℝ)+2)/(θ+i.val+2)) * (p^(z i) * ratio θ i ^ z i) := by
    rw [mixture θ _ hθ (by positivity),← mul_pow]
    have eq : θ/((i.val:ℝ)+2+θ) = p * ratio θ i := by
      unfold p ratio
      rw [add_comm θ 1]
      field_simp
      ring
    rw [eq,show ((i.val:ℝ)+2+θ) = θ+i.val+2 by ring]
  unfold likelihood normalizer score
  rw [mixture θ _ hθ one_pos]
  simp_rw [rule]
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum]
  have ex : p^(m-loadSites z) * p^(∑ i, z i) = p^m := by
    rw [← pow_add]
    exact congrArg (fun l => p^l) (Nat.sub_add_cancel (in_box.mp hz))
  change 1 / (1 + θ) * p ^ (m - loadSites z) * _ = 1 / (1 + θ) * p ^ m * _ * _
  conv => rhs; rw [← ex]
  ring

theorem likelihood_ratio {n m : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (P : Counts (2*n-2) → Matrix n m → ℝ) :
    poissonFailure θ P = conditionedFailure θ P := by
  have c : normalizer θ (2*n-2) m ≠ 0 := by
    unfold normalizer
    positivity
  unfold poissonFailure conditionedFailure partitionSum
  conv => rhs; rw [← mul_div_mul_left _ _ c]
  rw [mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro z hz
    rw [tilt hθ hz,mul_assoc]
  · apply sum_congr rfl
    intro z hz
    rw [tilt hθ hz]

theorem poisson_counterexample (θ : ℝ) (hθ : 0 < θ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ P : Counts (2*(2*k)^2-2) → Matrix ((2*k)^2) (2*k) → ℝ,
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), MatrixLaw (P z)) →
      (∀ z ∈ box (2*(2*k)^2-2) (2*k), eligible ((2*k)^2) (2*k) z →
        ∃ j, (2*k)^2 < j ∧ j ≤ 2*(2*k)^2 ∧ EpochTrace j (P z)) →
      1/36 - ε ≤ poissonFailure θ P := by
  filter_upwards [conditioned_quadratic θ hθ ε hε,eventually_gt_atTop 0] with k est hk
  intro P hp ep
  rw [likelihood_ratio hθ]
  apply est P hp
  intro z hz good
  obtain ⟨j,lo,hi,t⟩ := ep z hz good
  have kn : 2 ≤ (2*k)^2 := by nlinarith
  exact ⟨j,lo,hi,epoch_marginal _ (by omega) hi t⟩


end FrequencyUniqueness
