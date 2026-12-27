module

public import NetworkPrecision.Fair
public import NetworkPrecision.Display

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

omit [Fintype X] [DecidableEq X] in
/-- `lem:times` Vertex ages realize an integer calendar with contemporary tips. -/
theorem Proof.integer_gap_lengths (N : BinaryNetwork n X) :
    (∀ x, vertexAge N (N.leaf x) = 0) ∧
    (∀ e : Edge N, (gapLength N : ℝ) ≤ integerLength N e.1.1 e.1.2) := by
  constructor
  · intro x
    simp [vertexAge]
  · rintro ⟨⟨v,p⟩,hv⟩
    have hvp : v.val < p.val := N.older v p hv
    have step : vertexAge N v ≤ (v.val+1) * gapLength N := by
      unfold vertexAge
      split
      · exact Nat.zero_le _
      · exact le_rfl
    have le : gapLength N + vertexAge N v ≤ vertexAge N p := by
      conv_rhs => rw [vertexAge, ite_eq_right (N.not_tip hv)]
      calc
        _ ≤ gapLength N + (v.val+1) * gapLength N := Nat.add_le_add_left step _
        _ = ((v.val+1)+1) * gapLength N := by ring
        _ ≤ (p.val+1) * gapLength N := Nat.mul_le_mul_right _ (by omega)
    apply le_sub_iff_add_le.mpr
    exact_mod_cast le

lemma dyadic_tail (r m : ℕ) :
    (m : ℝ) * Real.exp (-((r+m+3 : ℕ) : ℝ)) ≤ (1 / 2^r : ℝ) / 8 := by
  have le : (2 : ℝ)^(r+m+3) ≤ Real.exp ((r+m+3 : ℕ) : ℝ) := by
    have j : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa only [← Real.exp_natCast_mul, mul_one] using
      pow_le_pow_left₀ (by norm_num) j (r+m+3)
  have h : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2^m * (2^r * 8 : ℝ) := by gcongr
    _ = (2:ℝ)^(r+m+3) := by rw [pow_add, pow_add]; ring
    _ ≤ _ := by simpa using le

omit [Fintype X] [DecidableEq X] in
lemma unit_pos (N : BinaryNetwork n X) : 0 < switchUnit N := by unfold switchUnit; positivity

/-- `thm:gap` The likelihood separates displayed topologies at dyadic scale. -/
theorem Proof.scaled_likelihood_gap (N : BinaryNetwork n X) (g : Clades X) :
    |topologyMass N (integerLength N) g - switchMass N g| ≤ switchUnit N / 8 ∧
    (switchCount N g = 0 → topologyMass N (integerLength N) g ≤ switchUnit N / 8) ∧
    (0 < switchCount N g → 7 * switchUnit N / 8 ≤ topologyMass N (integerLength N) g) := by
  have e := (Proof.integer_gap_lengths N).2
  have h : ∀ i : Edge N, 0 < integerLength N i.1.1 i.1.2 :=
    fun i => lt_of_lt_of_le (by unfold gapLength; positivity) (e i)
  have k : |topologyMass N (integerLength N) g - switchMass N g| ≤ switchUnit N / 8 := by
    apply (Proof.marginal_switch_bound N _ h g).trans
    apply (sum_le_sum (g := fun _ => Real.exp (-(gapLength N : ℝ)))
      (fun i _ => Real.exp_le_exp.mpr (neg_le_neg (e i)))).trans
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact dyadic_tail _ _
  refine ⟨k,?_,?_⟩
  · intro h₀
    have j := (abs_le.mp k).2
    simpa [switchMass, h₀] using j
  · intro h₁
    have l : switchUnit N ≤ switchMass N g := by
      unfold switchUnit switchMass
      exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
    linarith [(abs_le.mp k).1]

/-- `cor:relative` Relative precision detects containment. -/
theorem Proof.relative_evaluation_decides_containment (N : BinaryNetwork n X) (g : Clades X)
    (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤
      topologyMass N (integerLength N) g / 4) :
    (0 < switchCount N g ↔ switchUnit N / 2 < estimate) := by
  have gap := Proof.scaled_likelihood_gap N g
  have p := unit_pos N
  obtain ⟨lo,hi⟩ := abs_le.mp accuracy
  constructor
  · intro h
    linarith [gap.2.2 h]
  · intro h
    by_contra d
    linarith [gap.2.1 (Nat.eq_zero_of_not_pos d)]

/-- `cor:absolute` Absolute precision at the switching scale detects containment. -/
theorem Proof.absolute_evaluation_decides_containment (N : BinaryNetwork n X) (g : Clades X)
    (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤ switchUnit N / 8) :
    (0 < switchCount N g ↔ switchUnit N / 2 < estimate) := by
  have gap := Proof.scaled_likelihood_gap N g
  have p := unit_pos N
  obtain ⟨lo,hi⟩ := abs_le.mp accuracy
  constructor
  · intro h
    linarith [gap.2.2 h]
  · intro h
    by_contra d
    linarith [gap.2.1 (Nat.eq_zero_of_not_pos d)]

/-- `thm:count` Nearest-integer rounding recovers the number of displaying switchings. -/
theorem Proof.recover_count (N : BinaryNetwork n X) (g : Clades X) (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤ switchUnit N / 8) :
    ⌊(2 : ℝ) ^ Fintype.card (Reticulation N) * estimate + 1/2⌋₊ = switchCount N g := by
  have k := (Proof.scaled_likelihood_gap N g).1
  let m := (2 : ℝ) ^ Fintype.card (Reticulation N)
  have pos : 0 < m := by unfold m; positivity
  have e : m * switchMass N g = switchCount N g := mul_div_cancel₀ _ pos.ne'
  have t : m * switchUnit N = 1 := mul_div_cancel₀ _ pos.ne'
  have q : |m * estimate - switchCount N g| ≤ 1/4 := by
    rw [← e, ← mul_sub, abs_mul, abs_of_pos pos]
    calc
      _ ≤ m * (switchUnit N / 8 + switchUnit N / 8) :=
        mul_le_mul_of_nonneg_left
          ((abs_sub_le _ _ _).trans (add_le_add accuracy k)) pos.le
      _ = 1 / 4 := by linarith
  obtain ⟨lo,hi⟩ := abs_le.mp q
  change ⌊m * estimate + 1/2⌋₊ = switchCount N g
  rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) (switchCount N g)])]
  constructor <;> linarith

/-- `cor:display` The rounded evaluator counts switching vectors by their path-defined clades. -/
theorem Proof.display_count (N : BinaryNetwork n X) (g : Clades X) (estimate : ℝ)
    (accuracy : |estimate - topologyMass N (integerLength N) g| ≤ switchUnit N / 8) :
    ⌊(2 : ℝ) ^ Fintype.card (Reticulation N) * estimate + 1/2⌋₊ =
    (Finset.univ.filter (fun b : Reticulation N → Bool => display N b = g)).card := by
  rw [Proof.recover_count N g estimate accuracy, switchCount]
  simp_rw [Proof.switching_display]

end
end NetworkPrecision
