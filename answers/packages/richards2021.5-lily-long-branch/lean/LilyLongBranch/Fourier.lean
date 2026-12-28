import LilyLongBranch.Defs

namespace LilyLongBranch

noncomputable section

private lemma walsh_int_abs (g x : Letter) : |walshInt g x| = 1 := by
  unfold walshInt
  split_ifs <;> norm_num

theorem sign_abs (g : FourierIndex) (x : Word) : |sign g x| = 1 := by
  have h : |signInt g x| = 1 := by simp [signInt, abs_mul, walsh_int_abs]
  change |(signInt g x : ℝ)| = 1
  exact_mod_cast h

theorem zero_sign (x : Word) : sign zeroIndex x = 1 := by
  norm_num [sign, signInt, zeroIndex, fourth, xor4, walshInt]

private lemma first_cherry_count_int :
    (Finset.univ.filter firstCherry).card = 3 := by decide

private lemma other_character_count_int :
    (Finset.univ.filter (fun g : FourierIndex => g ≠ zeroIndex ∧ ¬firstCherry g)).card = 60 := by
  decide

theorem fourier_counts : Fintype.card FourierIndex = 64 ∧
    (Finset.univ.filter firstCherry).card = 3 ∧
    (Finset.univ.filter (fun g : FourierIndex => g ≠ zeroIndex ∧ ¬firstCherry g)).card = 60 := by
  exact ⟨by decide, first_cherry_count_int, other_character_count_int⟩

private lemma character_sum_int : ∀ a b c d : Letter,
    (∑ g : FourierIndex, if firstCherry g then
      signInt g ![a,b,c,d] else 0) = if c = d then 3 else -1 := by
  decide

theorem cherry_character_sum (x : Word) :
    (∑ g : FourierIndex, if firstCherry g then sign g x else 0) =
      pairStatistic (x 2) (x 3) := by
  have hx : x = ![x 0,x 1,x 2,x 3] := by
    ext i; fin_cases i <;> rfl
  rw [hx]
  have h := congrArg (fun n : ℤ => (n : ℝ)) (character_sum_int (x 0) (x 1) (x 2) (x 3))
  rw [Int.cast_sum] at h
  have hterm (g : FourierIndex) :
      ((if firstCherry g then signInt g ![x 0, x 1, x 2, x 3] else 0 : ℤ) : ℝ) =
        if firstCherry g then sign g ![x 0, x 1, x 2, x 3] else 0 := by
    split_ifs <;> simp [sign]
  simp_rw [hterm] at h
  by_cases heq : x 2 = x 3
  · simpa [pairStatistic, heq] using h
  · simpa [pairStatistic, heq] using h

theorem first_order_density (a β : ℝ) (x : Word) :
    density (firstOrder a β) x = 1 + a * β * pairStatistic (x 2) (x 3) := by
  have hz : ¬firstCherry zeroIndex := by decide
  have he : ∀ g : FourierIndex,
      sign g x * firstOrder a β g =
        (if g = zeroIndex then 1 else 0) +
          (if firstCherry g then sign g x else 0) * (a * β) := by
    intro g
    by_cases h : g = zeroIndex
    · subst g; simp [firstOrder, hz, zero_sign]
    · by_cases hc : firstCherry g <;> simp [firstOrder, h, hc]
  simp_rw [density, he]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, cherry_character_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The finite charge obstruction behind the extra factor β. Before the next
speciation, the only possible merger is of the last two lineages. -/
theorem noncherry_has_two_charges : ∀ g : FourierIndex,
    g ≠ zeroIndex → ¬firstCherry g →
      2 ≤ ((if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
        (if g.2.2 = 0 then 0 else 1) + (if fourth g = 0 then 0 else 1) : ℕ) ∧
      2 ≤ ((if g.1 = 0 then 0 else 1) + (if g.2.1 = 0 then 0 else 1) +
        (if xor4 g.2.2 (fourth g) = 0 then 0 else 1) : ℕ) := by
  decide

theorem pair_statistic_bound (a b : Letter) : |pairStatistic a b| ≤ 3 := by
  unfold pairStatistic
  split_ifs <;> norm_num

/-- Exact 3+60 character accounting, including the zero-frequency coefficient. -/
theorem density_remainder {c : FourierIndex → ℝ} {a β b : ℝ}
    (hb : 0 ≤ b) (hz : c zeroIndex = 1)
    (hc : ∀ g, firstCherry g → |c g - a * β| ≤ 4 * b ^ 2)
    (ho : ∀ g, g ≠ zeroIndex → ¬firstCherry g → |c g| ≤ 3 * b ^ 2)
    (x : Word) :
    |density c x - (1 + a * β * pairStatistic (x 2) (x 3))| ≤ 192 * b ^ 2 := by
  rw [← first_order_density a β x]
  have hterm : ∀ g : FourierIndex,
      |sign g x * c g - sign g x * firstOrder a β g| ≤
        if g = zeroIndex then 0 else if firstCherry g then 4 * b ^ 2 else 3 * b ^ 2 := by
    intro g
    rw [← mul_sub, abs_mul, sign_abs, one_mul]
    by_cases h : g = zeroIndex
    · subst g; simp [firstOrder, hz]
    · by_cases hch : firstCherry g
      · simpa [firstOrder, h, hch] using hc g hch
      · simpa [firstOrder, h, hch] using ho g h hch
  calc
    _ = |∑ g : FourierIndex, (sign g x * c g - sign g x * firstOrder a β g)| := by
      rw [Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ g : FourierIndex, |sign g x * c g - sign g x * firstOrder a β g| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g : FourierIndex, (if g = zeroIndex then 0 else
        if firstCherry g then 4 * b ^ 2 else 3 * b ^ 2) :=
      Finset.sum_le_sum (fun g _ => hterm g)
    _ = 192 * b ^ 2 := by
      have hzero : ¬firstCherry zeroIndex := by decide
      have hf : ∀ g : FourierIndex,
          (if g = zeroIndex then 0 else if firstCherry g then 4 * b ^ 2 else 3 * b ^ 2) =
          (if firstCherry g then 4 * b ^ 2 else 0) +
          (if g ≠ zeroIndex ∧ ¬firstCherry g then 3 * b ^ 2 else 0) := by
        intro g
        by_cases h : g = zeroIndex
        · subst g; simp [hzero]
        · by_cases hch : firstCherry g <;> simp [h, hch]
      simp_rw [hf]
      rw [Finset.sum_add_distrib]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        first_cherry_count_int, other_character_count_int]
      norm_num
      <;> ring

end
end LilyLongBranch
