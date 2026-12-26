module
public import RareStateSelection.Defs
public noncomputable section

namespace RareStateSelection

/-- Finite sums of tensor products are powers of their one-site sums. -/
theorem sum_iidLaw {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (k : ℕ) :
    (∑ x : Fin k → Ω, iidLaw P x) = (∑ x, P x) ^ k := by
  classical
  unfold iidLaw
  simpa only [Fintype.piFinset_univ] using (Finset.sum_pow' Finset.univ P k).symm

/-- Independent sampling preserves the probability-vector property. -/
theorem iid_probability {Ω : Type} [Fintype Ω] (P : Ω → ℝ) (hP : probabilityVector P)
    (k : ℕ) : probabilityVector (fun x : Fin k → Ω => iidLaw P x) :=
  ⟨fun _ => Finset.prod_nonneg fun _ _ => hP.1 _, by rw [sum_iidLaw, hP.2, one_pow]⟩

private theorem product_tv {Ω Γ : Type} [Fintype Ω] [Fintype Γ]
    (P Q : Ω → ℝ) (R S : Γ → ℝ) (hP : probabilityVector P) (hS : probabilityVector S) :
    tv (fun x : Ω × Γ => P x.1 * R x.2) (fun x : Ω × Γ => Q x.1 * S x.2) ≤
      tv P Q + tv R S := by
  unfold tv
  rw [Fintype.sum_prod_type]
  have pointwise (i : Ω) (j : Γ) :
      |P i * R j - Q i * S j| ≤ P i * |R j - S j| + |P i - Q i| * S j := by
    rw [show P i * R j - Q i * S j =
      P i * (R j - S j) + (P i - Q i) * S j by ring]
    calc
      _ ≤ |P i * (R j - S j)| + |(P i - Q i) * S j| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hP.1 i), abs_of_nonneg (hS.1 j)]
  have bound := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Ω)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Γ)) => pointwise i j))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hS.2, mul_one] at bound
  rw [hP.2, one_mul] at bound
  linarith

/-- Total variation grows at most linearly in the number of observations. -/
theorem iid_tv_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (k : ℕ) :
    tv (fun x : Fin k → Ω => iidLaw P x) (fun x : Fin k → Ω => iidLaw Q x) ≤
      (k : ℝ) * tv P Q := by
  induction k with
  | zero => simp [tv, iidLaw]
  | succ k ih =>
    have hsplit : tv (fun x : Fin (k + 1) → Ω => iidLaw P x)
        (fun x : Fin (k + 1) → Ω => iidLaw Q x) =
        tv (fun x : Ω × (Fin k → Ω) => P x.1 * iidLaw P x.2)
          (fun x : Ω × (Fin k → Ω) => Q x.1 * iidLaw Q x.2) := by
      unfold tv
      congr 1
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Ω)).sum_comp]
      simp [Fin.consEquiv, iidLaw, Fin.prod_univ_succ]
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    exact (product_tv P Q _ _ hP (iid_probability Q hQ k)).trans (by linarith)

/-- A randomized selector under equal priors has success at most
`(1 + k * tv P Q) / 2` on independent observations. -/
theorem iid_selection_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (k : ℕ)
    (chooseSecond : (Fin k → Ω) → ℝ)
    (decision : ∀ x, chooseSecond x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ x, (iidLaw P x * (1 - chooseSecond x) + iidLaw Q x * chooseSecond x)) / 2 ≤
      (1 + (k : ℝ) * tv P Q) / 2 := by
  have massP := (iid_probability P hP k).2
  have massQ := (iid_probability Q hQ k).2
  have pointwise (x) :
      iidLaw P x * (1 - chooseSecond x) + iidLaw Q x * chooseSecond x ≤
      (iidLaw P x + iidLaw Q x + |iidLaw P x - iidLaw Q x|) / 2 := by
    rcases le_total (iidLaw P x) (iidLaw Q x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (decision x).2)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (decision x).1]
  have bound := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin k → Ω))) => pointwise x)
  simp only [← Finset.sum_div, Finset.sum_add_distrib, massP, massQ] at bound
  rw [Finset.sum_add_distrib]
  have tensor := iid_tv_bound P Q hP hQ k
  change (∑ x : Fin k → Ω, |iidLaw P x - iidLaw Q x|) / 2 ≤ (k : ℝ) * tv P Q at tensor
  linarith

/-- A joint law bounds total variation by its mass on unequal outcomes. -/
theorem tv_le_coupling {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P Q : Ω → ℝ) (joint : Ω → Ω → ℝ)
    (nonnegative : ∀ i j, 0 ≤ joint i j)
    (leftMarginal : ∀ i, (∑ j, joint i j) = P i)
    (rightMarginal : ∀ j, (∑ i, joint i j) = Q j) :
    tv P Q ≤ ∑ i, ∑ j, if i = j then 0 else joint i j := by
  let off i j := if i = j then 0 else joint i j
  have hleft (i : Ω) : P i = joint i i + ∑ j, off i j := by
    have diagonal : (∑ j, if i = j then joint i j else 0) = joint i i := by simp
    rw [← leftMarginal i, ← diagonal, ← Finset.sum_add_distrib]
    congr 1
    funext j
    by_cases h : i = j
    · simp [h, off]
    · simp [h, off]
  have hright (i : Ω) : Q i = joint i i + ∑ j, off j i := by
    have diagonal : (∑ j, if j = i then joint j i else 0) = joint i i := by simp
    rw [← rightMarginal i, ← diagonal, ← Finset.sum_add_distrib]
    congr 1
    funext j
    by_cases h : i = j
    · simp [h, off]
    · simp [Ne.symm h, off]
  have ho (i j : Ω) : 0 ≤ off i j := by
    dsimp [off]
    split
    · exact le_rfl
    · exact nonnegative i j
  have hpoint (i : Ω) : |P i - Q i| ≤ (∑ j, off i j) + ∑ j, off j i := by
    rw [hleft, hright, add_sub_add_left_eq_sub]
    calc
      _ ≤ |∑ j, off i j| + |∑ j, off j i| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (∑ j, off i j) (-(∑ j, off j i))
      _ = _ := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => ho i j),
          abs_of_nonneg (Finset.sum_nonneg fun j _ => ho j i)]
  unfold tv
  calc
    _ ≤ (∑ i, ((∑ j, off i j) + ∑ j, off j i)) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpoint i) (by norm_num)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j => off j i)]
      change ((∑ i, ∑ j, off i j) + (∑ i, ∑ j, off i j)) / 2 = ∑ i, ∑ j, off i j
      ring

/-- Along a homogeneous equal-input stem, the non-major marginal contracts
toward the replacement mass by the fidelity on each edge. -/
theorem stem_minor_mass (theta epsilon : ℝ) (m : ℕ) :
    (fun p => theta * p + (1 - theta) * epsilon)^[m] (3 / 4) =
      (3 / 4 : ℝ) * theta ^ m + (1 - theta ^ m) * epsilon := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      ring

/-- The probability bound from the stem marginal and the tail redraw
budget is at most the rare-state total-variation budget. -/
theorem rare_bound_of_redraw_budget (m : ℕ) (theta epsilon : ℝ)
    (fidelity : 0 ≤ theta) (mass : 0 ≤ epsilon) :
    (fun p => theta * p + (1 - theta) * epsilon)^[m] (3 / 4) +
      12 * (1 - theta) * epsilon ≤ rareBound m theta epsilon := by
  rw [stem_minor_mass, rareBound]
  nlinarith [mul_nonneg (pow_nonneg fidelity m) mass]

end RareStateSelection
