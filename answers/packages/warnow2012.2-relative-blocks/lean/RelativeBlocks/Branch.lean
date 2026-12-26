module
public import RelativeBlocks.BranchDefs

@[expose] public noncomputable section
open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter
namespace RelativeBlocksProof

/-- `lem:edge` Mean signed contribution of one parent symbol. -/
theorem edge_spin (e : Branch) (x inserts : ℝ) :
    e.p * ((1 + e.θ) / 2 * x + (1 - e.θ) / 2 * (-x)) +
      inserts * (1 / 2 * 1 + 1 / 2 * (-1)) = transmission e * x := by
  unfold transmission
  ring

/-- `lem:edge` Sum of the signed contributions across a parent word. -/
theorem word_spin (e : Branch) (s : Word) (ins : Bool → ℝ) :
    (s.map fun b =>
      let x : ℝ := if b then 1 else -1
      e.p * ((1 + e.θ) / 2 * x + (1 - e.θ) / 2 * (-x)) +
        ins b * (1 / 2 * 1 + 1 / 2 * (-1))).sum = transmission e * spinTotal s := by
  induction s with
  | nil => simp [spinTotal]
  | cons b s ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [spinTotal, List.map_cons, List.sum_cons]
    unfold transmission
    ring

/-- `lem:edge` Along a path the conditional signed means multiply. -/
theorem ancestral_spin (E : Branch → Operator) (h : edgeLaw E) (es : List Branch) (s : Word) :
    ancestral E es spinTotal s = signal es * spinTotal s := by
  induction es generalizing s with
  | nil => simp [ancestral, signal]
  | cons e es ih =>
    change E e (ancestral E es spinTotal) s = _
    rw [funext ih, h.1]
    simp [signal, mul_comm]

/-- `lem:edge` Along a path the expected length factors multiply. -/
theorem ancestral_length (E : Branch → Operator) (h : edgeLaw E) (es : List Branch) (s : Word) :
    ancestral E es expectedSize s = growth es * expectedSize s := by
  induction es generalizing s with
  | nil => simp [ancestral, growth]
  | cons e es ih =>
    change E e (ancestral E es expectedSize) s = _
    rw [funext ih, h.2]
    simp [growth, mul_comm]

/-- `lem:path` Cross moment from the two conditional means at a fork. -/
theorem fork_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Branch → Operator) (h : edgeLaw E) (left right : List Branch) (word : Ω → Word)
    (A B : Ω → ℝ) (m : ℝ) (hm : (∫ ω, (spinTotal (word ω)) ^ 2 ∂μ) = m)
    (hcross : (∫ ω, A ω * B ω ∂μ) =
      ∫ ω, ancestral E left spinTotal (word ω) * ancestral E right spinTotal (word ω) ∂μ) :
    (∫ ω, A ω * B ω ∂μ) = m * signal left * signal right := by
  rw [hcross]
  simp_rw [ancestral_spin E h]
  trans ∫ ω, (signal left * signal right) * (spinTotal (word ω)) ^ 2 ∂μ
  · apply integral_congr_ae
    filter_upwards with ω
    ring
  rw [integral_const_mul, hm]
  ring

lemma growth_pos (es : List Branch) : 0 < growth es := by
  induction es with
  | nil => simp [growth]
  | cons e es ih =>
    change 0 < e.m * growth es
    exact mul_pos (lt_of_lt_of_le e.hp e.hm) ih

lemma attenuation_bounds (e : Branch) : 0 < attenuation e ∧ attenuation e < 1 := by
  have hp := lt_of_lt_of_le e.hp e.hm
  have hs := Real.sqrt_pos.mpr hp
  unfold attenuation transmission
  refine ⟨div_pos (mul_pos e.hp e.ht) hs, (div_lt_one hs).mpr ?_⟩
  nlinarith [Real.sq_sqrt hp.le, e.strict]

/-- `lem:path` Strict attenuation gives a positive branch length. -/
theorem edge_length_pos (e : Branch) : 0 < -Real.log (attenuation e) := by
  exact neg_pos.mpr (Real.log_neg (attenuation_bounds e).1 (attenuation_bounds e).2)

lemma path_nonneg (es : List Branch) : 0 ≤ pathLength es := by
  induction es with
  | nil => simp [pathLength]
  | cons e es ih => exact add_nonneg (edge_length_pos e).le ih

lemma path_factor (es : List Branch) :
    Real.exp (-pathLength es) = signal es / Real.sqrt (growth es) := by
  induction es with
  | nil => simp [pathLength, signal, growth]
  | cons e es ih =>
    change Real.exp (-(-Real.log (attenuation e) + pathLength es)) =
      transmission e * signal es / Real.sqrt (e.m * growth es)
    rw [neg_add, neg_neg, Real.exp_add, Real.exp_log (attenuation_bounds e).1, ih,
      Real.sqrt_mul (le_trans e.hp.le e.hm)]
    exact div_mul_div_comm _ _ _ _

/-- `lem:path` Normalizing the cross moment gives the exponential of minus the path length. -/
theorem normalized_path (m : ℝ) (hm : 0 < m) (left right : List Branch) :
    m * signal left * signal right / Real.sqrt ((m * growth left) * (m * growth right)) =
      Real.exp (-pathLength (left ++ right)) := by
  have hadd : pathLength (left ++ right) = pathLength left + pathLength right := by
    simp [pathLength]
  rw [hadd, neg_add, Real.exp_add, path_factor, path_factor, div_mul_div_comm,
    show m * growth left * (m * growth right) = m ^ 2 * (growth left * growth right) by ring,
    Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le, Real.sqrt_mul (growth_pos left).le,
    mul_assoc m (signal left), mul_div_mul_left _ _ hm.ne']

end RelativeBlocksProof
