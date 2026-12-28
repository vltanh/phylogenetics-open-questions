module

public import MultitypeSackin.Defs

@[expose] public section

namespace MultitypeSackin

private theorem column_sum {d : ℕ} (m : Model d) (i : Fin d) :
    ∑ j, immigration m j i = 2 * m.rate i := by
  simp only [immigration, ← Finset.sum_mul]
  have h : ∑ j, offspring m j i = 2 := by
    simp only [offspring]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a, ∑ b, ∑ j, m.child i a b *
          ((if j = a then 1 else 0) + (if j = b then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ a, ∑ b, m.child i a b * 2 := by
        norm_num [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 := by
        simp [← Finset.sum_mul, m.child_mass]
  rw [h]

private theorem growth_column {d : ℕ} (m : Model d) (i : Fin d) :
    ∑ j, growth m j i = m.rate i := by
  simp [growth, Finset.sum_sub_distrib, column_sum, eq_comm (a := i), two_mul]

private theorem eigenvalue_eq {d : ℕ} {m : Model d} (P : Perron m) :
    P.α = ∑ i, m.rate i * P.v i := by
  calc
    P.α = ∑ j, P.α * P.v j := by rw [← Finset.mul_sum, P.unit, mul_one]
    _ = ∑ j, ∑ i, growth m j i * P.v i := Finset.sum_congr rfl fun j _ => (P.rightEq j).symm
    _ = ∑ i, m.rate i * P.v i := by
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, growth_column]

private theorem immigration_nonnegative {d : ℕ} (m : Model d) (j i : Fin d) :
    0 ≤ immigration m j i := by
  unfold immigration offspring
  refine mul_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (m.child_nonneg i a b) (add_nonneg ?_ ?_)) (m.rate_pos i).le
  all_goals split <;> norm_num

private theorem immigration_right {d : ℕ} {m : Model d} (P : Perron m) (j : Fin d) :
    ∑ i, immigration m j i * P.v i = (P.α + m.rate j) * P.v j := by
  have h (i : Fin d) : immigration m j i =
      growth m j i + (if i = j then m.rate i else 0) := by simp [growth]
  simp [h, add_mul, Finset.sum_add_distrib, P.rightEq]

private theorem immigration_left {d : ℕ} {m : Model d} (P : Perron m) (i : Fin d) :
    ∑ j, P.w j * immigration m j i = P.w i * (P.α + m.rate i) := by
  have h (j : Fin d) : immigration m j i =
      growth m j i + (if j = i then m.rate i else 0) := by simp [growth, eq_comm]
  simp [h, mul_add, Finset.sum_add_distrib, P.leftEq, mul_comm P.α]

/-- The finite Perron coefficient is at least two, with equality at equal rates. -/
theorem perron_lower_bound (d : ℕ) (m : Model d) (P : Perron m)
    (connected : irreducible m) :
    2 ≤ coefficient P ∧ (coefficient P = 2 ↔ ∀ i j, m.rate i = m.rate j) := by
  let F (j i : Fin d) := P.w j * immigration m j i * P.v i
  let β := ∑ j, ∑ i, F j i
  let L := ∑ i, P.w i * m.rate i * P.v i
  have hw (i : Fin d) := (P.positive i).1
  have hv (i : Fin d) := (P.positive i).2
  have hF (j i : Fin d) : 0 ≤ F j i :=
    mul_nonneg (mul_nonneg (hw j).le (immigration_nonnegative m j i)) (hv i).le
  have hrow (j : Fin d) : ∑ i, F j i = P.w j * ((P.α + m.rate j) * P.v j) := by
    simp [F, mul_assoc, ← Finset.mul_sum, immigration_right]
  have hcol (i : Fin d) : ∑ j, F j i = P.w i * ((P.α + m.rate i) * P.v i) := by
    rw [show (∑ j, F j i) = (∑ j, P.w j * immigration m j i) * P.v i by
      simp only [F, Finset.sum_mul]]
    rw [immigration_left, mul_assoc]
  have hβ : β = P.α + L := by
    calc
      β = ∑ j, (P.α * (P.w j * P.v j) + P.w j * m.rate j * P.v j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hrow]
        ring
      _ = P.α + L := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, P.dualUnit, L]
  have hlog : ∑ j, ∑ i, F j i * Real.log (P.w i / P.w j) = 0 := by
    simp only [Real.log_div (hw _).ne' (hw _).ne', mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun j i => F j i * Real.log (P.w i))]
    simp [← Finset.sum_mul, hrow, hcol]
  have hratio : ∑ j, ∑ i, F j i * (P.w i / P.w j) = 2 * L := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, ∑ j, immigration m j i * (P.w i * P.v i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [F]
        field_simp [(hw j).ne']
      _ = 2 * L := by
        simp only [← Finset.sum_mul, column_sum, L, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  let defect (j i : Fin d) :=
    F j i * (P.w i / P.w j - 1 - Real.log (P.w i / P.w j))
  have hdef (j i : Fin d) : 0 ≤ defect j i :=
    mul_nonneg (hF j i) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos (hw i) (hw j))))
  have hsum : ∑ j, ∑ i, defect j i = 2 * L - β := by
    simp only [defect, mul_sub, mul_one, Finset.sum_sub_distrib, hlog, hratio, sub_zero, β]
  have hle : 2 * P.α ≤ β := by
    have h := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hdef j i))
    rw [hsum] at h
    linarith
  change 2 ≤ β / P.α ∧ (β / P.α = 2 ↔ _)
  refine ⟨(le_div_iff₀ P.alphaPos).2 hle, ?_⟩
  constructor
  · intro h
    have hz : ∑ j, ∑ i, defect j i = 0 := by
      have he := (div_eq_iff P.alphaPos.ne').mp h
      rw [hsum]
      linarith
    have hedge (i j : Fin d) (he : 0 < offspring m j i) : P.w i = P.w j := by
      have hj : ∑ i, defect j i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun i _ => hdef k i).mp hz
          j (Finset.mem_univ j)
      have hij : defect j i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hdef j k).mp hj i (Finset.mem_univ i)
      have hpos : 0 < F j i := mul_pos (mul_pos (hw j) (mul_pos he (m.rate_pos i))) (hv i)
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos (hw i) (hw j))
        (show P.w i / P.w j ≠ 1 from fun hr => hne (by
          simpa using (div_eq_iff (hw j).ne').mp hr))
      exact (ne_of_gt (mul_pos hpos (sub_pos.mpr hlt))) hij
    have heq (i j : Fin d) : P.w i = P.w j := by
      induction connected i j with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (hedge _ _ edge)
    have hr (i : Fin d) : m.rate i = P.α := by
      have hleft := P.leftEq i
      conv at hleft =>
        lhs
        congr
        · skip
        · ext j
          rw [heq j i]
      rw [← Finset.mul_sum, growth_column] at hleft
      exact mul_left_cancel₀ (hw i).ne' (hleft.trans (mul_comm _ _))
    exact fun i j => (hr i).trans (hr j).symm
  · intro h
    have hr : ∀ i, m.rate i = P.α := by
      intro i
      rw [eigenvalue_eq P]
      simp [← h i, ← Finset.mul_sum, P.unit]
    have hL : L = P.α := by
      simp only [L, hr]
      calc
        _ = P.α * ∑ i, P.w i * P.v i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = P.α := by simp [P.dualUnit]
    exact (div_eq_iff P.alphaPos.ne').2 (by linarith)

private theorem sum_map_erase {A : Type} (p : List A) (i : Fin p.length) (f : A → ℕ) :
    (p.eraseIdx i.val |>.map f).sum + f (p.get i) = (p.map f).sum := by
  have hp : p.take i.val ++ [p.get i] ++ p.drop (i.val + 1) = p := by
    rw [show p.take i.val ++ [p.get i] = p.take (i.val + 1) from
      List.take_append_getElem i.isLt]
    exact List.take_append_drop _ _
  have h := congrArg (fun q : List A => (q.map f).sum) hp
  rw [List.eraseIdx_eq_take_drop_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero] at h ⊢
  omega

/-- Removing the parent and adding its daughters updates the type-depth total. -/
theorem split_depth_total {d : ℕ} (p : Population d) (i : Fin p.length)
    (j k z : Fin d) :
    depthSum (split p i j k) z + (if (p.get i).1 = z then (p.get i).2 else 0) =
      depthSum p z + (if j = z then (p.get i).2 + 1 else 0) +
        (if k = z then (p.get i).2 + 1 else 0) := by
  have h := sum_map_erase p i (fun leaf => if leaf.1 = z then leaf.2 else 0)
  simp only [depthSum, split, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at *
  omega

/-- The normalized reset mean advances by the harmonic and imbalance terms. -/
theorem reset_normalized_step (a : ℝ) (valid : -2 < a) (n : ℕ) :
    (resetMeans a (n + 3)).1 / ((n : ℝ) + 3) -
        (resetMeans a (n + 2)).1 / ((n : ℝ) + 2) =
      2 / ((n : ℝ) + 3) + correctionSummand a (n + 2) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [resetMeans, correctionSummand, ite_eq_right (by omega)]
  push_cast
  field_simp [show (n : ℝ) + 2 + a ≠ 0 by linarith,
    show (n : ℝ) + 3 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
  ring

/-- The finite reset correction is the sum of the normalized increments. -/
theorem reset_finite_sum (a : ℝ) (valid : -2 < a) (n : ℕ) :
    (resetMeans a (n + 2)).1 / ((n : ℝ) + 2) =
      1 + ∑ k ∈ Finset.range n, (2 / ((k : ℝ) + 3) + correctionSummand a (k + 2)) := by
  induction n with
  | zero => norm_num [resetMeans]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    push_cast
    have h := reset_normalized_step a valid n
    simp only [add_assoc] at h ⊢
    linarith

end MultitypeSackin
