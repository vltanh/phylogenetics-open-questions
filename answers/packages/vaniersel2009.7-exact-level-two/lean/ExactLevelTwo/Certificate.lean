module
public import ExactLevelTwo.Defs
public noncomputable section

namespace ExactLevelTwo

open Finset

/-- For the sidewise induction, the convex contribution from a list of positive
child masses is bounded by the mass split across individual leaves or by a single child. -/
theorem side_convex_bound {ι : Type} (children : Finset ι)
    (size : ι → ℝ) (hsize : ∀ i ∈ children, 0 ≤ size i)
    (beta L : ℝ) (hbeta : 0 ≤ beta) :
    let total := ∑ i ∈ children, size i
    (∑ i ∈ children, (beta*(size i)^3 - L*(size i)^2/2)) ≤
      max 0 (beta*total^3 - L*total^2/2) := by
  let total := ∑ i ∈ children, size i
  let phi := fun x => beta*x^2-L*x/2
  have htotal : 0 ≤ total := Finset.sum_nonneg hsize
  have hle (i : ι) (hi : i ∈ children) : size i ≤ total := Finset.single_le_sum hsize hi
  have hpoint (i : ι) (hi : i ∈ children) :
      phi (size i) ≤ max 0 (phi total) := by
    rcases htotal.eq_or_lt with hz | hp
    · have hzero : size i = 0 := le_antisymm (by simpa [← hz] using hle i hi) (hsize i hi)
      rw [hzero]
      simp [phi]
    · have hr₀ : 0 ≤ size i / total := div_nonneg (hsize i hi) hp.le
      have hr₁ : size i / total ≤ 1 := (div_le_one hp).2 (hle i hi)
      have hchord : phi (size i) ≤ (size i / total) * phi total := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hp).2
        dsimp [phi]
        have hh := mul_nonneg (mul_nonneg hbeta (hsize i hi)) (sub_nonneg.mpr (hle i hi))
        have heq : size i * (beta * total ^ 2 - L * total / 2) -
            (beta * size i ^ 2 - L * size i / 2) * total =
            beta * size i * (total - size i) * total := by ring
        linarith [mul_nonneg hh hp.le]
      exact hchord.trans ((mul_le_mul_of_nonneg_left (le_max_right _ _) hr₀).trans
        (mul_le_of_le_one_left (le_max_left _ _) hr₁))
  calc
    _ = ∑ i ∈ children, size i * phi (size i) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [phi]
      ring
    _ ≤ ∑ i ∈ children, size i * max 0 (phi total) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (hsize i hi)
    _ = max 0 (beta*total^3 - L*total^2/2) := by
      rw [← Finset.sum_mul]
      change total * max 0 (phi total) = _
      rw [mul_max_of_nonneg _ _ htotal, mul_zero]
      congr 1
      dsimp [phi]
      ring

/-- A simplex cubic with nonpositive polarized coefficients is nonpositive. -/
theorem bernstein_cubic_nonpositive {ι : Type} (vertices : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ vertices, 0 ≤ x i) (polar : ι → ι → ι → ℝ)
    (certificate : ∀ i ∈ vertices, ∀ j ∈ vertices, ∀ k ∈ vertices, polar i j k ≤ 0) :
    (∑ i ∈ vertices, ∑ j ∈ vertices, ∑ k ∈ vertices, polar i j k * x i * x j * x k) ≤ 0 := by
  exact Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => Finset.sum_nonpos fun k hk =>
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (certificate i hi j hj k hk) (hx i hi)) (hx j hj)) (hx k hk)

private theorem admissible_denom_nonnegative (g : Shape) (I : Finset ℕ) (w : ℕ → ℝ)
    (hw : admissible g I w) : 0 ≤ denom I w := by
  rcases hw with ⟨hI, _, hw, hsum⟩
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ i ∈ I, w i := by
      apply Finset.sum_le_sum
      intro i hi
      have hwi := hw i (hI hi)
      have hone : w i ≤ 1 := (Finset.single_le_sum hw (hI hi)).trans_eq hsum
      have hsquare : w i ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hwi hone 2
      calc
        _ = w i * (w i ^ 2) := by ring
        _ ≤ w i * 1 := mul_le_mul_of_nonneg_left hsquare hwi
        _ = _ := mul_one _
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hI fun i hi _ => hw i hi).trans_eq hsum

/-- A homogeneous generator certificate bounds every ratio, including degenerate
mass assignments where the denominator vanishes. -/
theorem ratio_bound_of_certificate (bound : ℝ) (hbound : 0 ≤ bound)
    (certificate : ∀ g I w, admissible g I w → sixA g I w ≤ bound*denom I w) :
    ∀ v ∈ ratios, v ≤ bound := by
  intro v hv
  obtain ⟨g, I, w, hw, rfl⟩ := hv
  have hd := admissible_denom_nonnegative g I w hw
  rcases hd.eq_or_lt with hzero | hpos
  · simp [← hzero, hbound]
  · exact (div_le_iff₀ hpos).2 (certificate g I w hw)

/-- At a positive universal fraction, each finite nonempty triplet input
admits a network attaining at least the supremal guaranteed coverage. -/
theorem finite_guarantee_of_positive (positive : 0 < tau 2)
    (n : ℕ) (hn : 3 ≤ n) (T : Finset Triple) (subset : T ⊆ profile n) (nonempty : T.Nonempty) :
    ∃ N : Network, Valid N n 2 ∧ tau 2 * (T.card : ℝ) ≤ score N T := by
  classical
  let guaranteed : Set ℝ := {p | 0 ≤ p ∧ ∀ n, 3 ≤ n → ∀ T ⊆ profile n, T.Nonempty →
    ∃ N : Network, Valid N n 2 ∧ p*T.card ≤ (score N T : ℝ)}
  have hsup : tau 2 = sSup guaranteed := rfl
  have hnon : guaranteed.Nonempty := by
    by_contra h
    have he : guaranteed = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [hsup, he, Real.sSup_empty] at positive
    exact (lt_irrefl 0) positive
  let available := (Finset.range (T.card+1)).filter fun m =>
    ∃ N : Network, Valid N n 2 ∧ score N T = m
  have hmem (N : Network) (valid : Valid N n 2) : score N T ∈ available := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)),
      ⟨N, valid, rfl⟩⟩
  have havail : available.Nonempty := by
    obtain ⟨p, hp⟩ := hnon
    obtain ⟨N, hv, _⟩ := hp.2 n hn T subset nonempty
    exact ⟨score N T, hmem N hv⟩
  let top := available.max' havail
  have htop : top ∈ available := Finset.max'_mem _ _
  have hcard : (0:ℝ) < T.card := Nat.cast_pos.mpr nonempty.card_pos
  have hle : tau 2 ≤ (top : ℝ) / T.card := by
    rw [hsup]
    apply csSup_le hnon
    intro p hp
    obtain ⟨N, hv, hs⟩ := hp.2 n hn T subset nonempty
    have hscore : score N T ≤ top := Finset.le_max' available _ (hmem N hv)
    exact (le_div_iff₀ hcard).2 (hs.trans (Nat.cast_le.mpr hscore))
  obtain ⟨_, N, valid, hscore⟩ := Finset.mem_filter.mp htop
  exact ⟨N, valid, by rw [hscore]; exact (le_div_iff₀ hcard).1 hle⟩

end ExactLevelTwo
