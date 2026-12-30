module

public import GraphPruning.Comparison

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

theorem exp_ceiling {u : ℝ} {k : ℕ} (hu : 0 ≤ u) (h : 2*u ≤ (k:ℝ)+2) :
    Real.exp u ≤ expCeiling u k := by
  have hs : HasSum (term u) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have nn (j : ℕ) : 0 ≤ term u j := by unfold term; positivity
  have tail (j : ℕ) : term u (j + (k+1)) ≤ term u (k+1) * (1/2)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he (m : ℕ) : term u (m+1) = term u m * (u/((m:ℝ)+1)) := by
        rw [term, term, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [Nat.succ_add, he, pow_succ, ← mul_assoc]
      apply mul_le_mul ih _ (by positivity) ((nn _).trans ih)
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have he := hs.summable.sum_add_tsum_nat_add (k+1)
  rw [hs.tsum_eq] at he
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (term u (k+1))
  have hp := ((summable_nat_add_iff (k+1)).mpr hs.summable).tsum_le_tsum tail ht.summable
  rw [ht.tsum_eq] at hp
  norm_num at hp
  unfold expCeiling
  linarith

variable {X : Type*} [Fintype X] (C : ClockTable X)

theorem table_certificate {p dp : ℝ → X → ℝ} {T : ℝ} (h : Dominates C p dp T)
    (v : X → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ p 0 i) (k : ℕ)
    (ht : 0 ≤ T) (hk : 2 * (C.rate*T) ≤ (k:ℝ)+2) (i : X) :
    0 ≤ certified C v k T i ∧ certified C v k T i ≤ p T i := by
  have he := exp_ceiling (mul_nonneg C.nonneg ht) hk
  have hp := (Real.exp_pos _).trans_le he
  have hn (j : ℕ) (x : X) : 0 ≤ iterateTable C v j x := by
    induction j generalizing x with
    | zero => exact (hv x).1
    | succ j ih => exact sum_nonneg fun y _ => mul_nonneg (C.positive x y) (ih y)
  unfold certified
  constructor
  · exact div_nonneg (sum_nonneg (fun j _ =>
      mul_nonneg (by unfold term; positivity) (hn j i))) hp.le
  · rw [div_le_iff₀ hp, mul_comm (p T i)]
    exact (section_le C h v (fun x => (hv x).2) k T ⟨ht,le_rfl⟩ i).trans
      (mul_le_mul_of_nonneg_right he (h T ⟨ht,le_rfl⟩ i).1)

end GraphPruning.Proof
