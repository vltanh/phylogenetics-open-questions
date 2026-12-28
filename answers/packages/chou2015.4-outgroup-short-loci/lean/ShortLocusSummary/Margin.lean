module

public import ShortLocusSummary.Concentration

@[expose] public section

open scoped BigOperators

namespace ShortLocusSummary

private theorem marginal_law (joint : Quartet → Quartet → ℝ)
    (h : isLaw (fun p : Quartet × Quartet => joint p.1 p.2)) :
    isLaw (secondMarginal joint) := by
  refine ⟨fun r => Finset.sum_nonneg (fun q _ => h.1 (q, r)), ?_⟩
  unfold secondMarginal
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type] using h.2

/-- A coupling changes the mass of each topology by at most the
probability that its two topology labels disagree. -/
theorem marginal_perturbation (joint : Quartet → Quartet → ℝ)
    (h : ∀ q r, 0 ≤ joint q r) (q : Quartet) :
    |secondMarginal joint q - firstMarginal joint q| ≤ mismatch joint := by
  classical
  let off (a b : Quartet) := if b = a then 0 else joint a b
  have hoff (a b : Quartet) : 0 ≤ off a b := by
    dsimp [off]
    split
    · exact le_rfl
    · exact h a b
  have hrow : firstMarginal joint q = joint q q + ∑ r, off q r := by
    have he (r : Quartet) : joint q r = (if r = q then joint q q else 0) + off q r := by
      by_cases hr : r = q <;> simp [off, hr]
    unfold firstMarginal
    conv_lhs => enter [2, r]; rw [he r]
    simp [Finset.sum_add_distrib]
  have hcol : secondMarginal joint q = joint q q + ∑ r, off r q := by
    have he (r : Quartet) : joint r q = (if q = r then joint q q else 0) + off r q := by
      by_cases hr : q = r <;> simp [off, hr]
    unfold secondMarginal
    conv_lhs => enter [2, r]; rw [he r]
    simp [Finset.sum_add_distrib]
  have hrow_le : ∑ r, off q r ≤ mismatch joint :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hoff a b))
      (Finset.mem_univ q)
  have hcol_le : ∑ r, off r q ≤ mismatch joint := by
    change _ ≤ ∑ a, ∑ b, off a b
    rw [Finset.sum_comm]
    exact Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun a _ => hoff a b))
      (Finset.mem_univ q)
  rw [hcol, hrow, abs_le]
  have hra := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => hoff q r)
  have hca := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => hoff r q)
  constructor <;> linarith

theorem recovery_margin
    {m : ℕ} (joint : Fin m → Quartet → Quartet → ℝ)
    (hjoint : ∀ j, isLaw (fun p : Quartet × Quartet => joint j p.1 p.2))
    (target : Quartet) (t err : ℝ) (_ht : 0 < t)
    (he : 2 * err < 1 - Real.exp (-t))
    (htrue : ∀ j, firstMarginal (joint j) = quartetMass t target)
    (herror : ∀ j, mismatch (joint j) ≤ err) :
    sampleError (fun j => secondMarginal (joint j)) target ≤
      2 * Real.exp (-(m : ℝ) * (1 - Real.exp (-t) - 2 * err)^2 / 2) := by
  apply sample_margin _ (fun j => marginal_law (joint j) (hjoint j)) target _
    (sub_pos.mpr he)
  intro j q hq
  have htgt := marginal_perturbation (joint j) (fun a b => (hjoint j).1 (a, b)) target
  have hriv := marginal_perturbation (joint j) (fun a b => (hjoint j).1 (a, b)) q
  rw [htrue j, quartetMass, ite_eq_left rfl] at htgt
  rw [htrue j, quartetMass, ite_eq_right hq.symm] at hriv
  linarith [(abs_le.mp htgt).1, (abs_le.mp hriv).2, herror j]

end ShortLocusSummary
