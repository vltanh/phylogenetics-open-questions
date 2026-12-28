import HaarCorrection.Extremal

namespace HaarCorrection
section FiniteLaws

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem envelope_ge_one (L : ProbabilityPair Ω) {M : ℝ}
    (hb : ∀ x, L.P x ≤ M * L.Q x) : 1 ≤ M := by
  calc
    1 = ∑ x, L.P x := L.p_sum.symm
    _ ≤ ∑ x, M * L.Q x := Finset.sum_le_sum (fun x _ => hb x)
    _ = M := by rw [← Finset.mul_sum, L.q_sum, mul_one]

/-- Any one-proposal accept/reject correction has success probability at most `1/M`. -/
theorem rejection_upper (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (x : Ω) (hx : L.P x = M * L.Q x) {a : Ω → ℝ} {c : ℝ}
    (hc : ExactCorrection L a c) : c ≤ 1 / M := by
  have he : a x = c * M := by
    apply mul_left_cancel₀ (ne_of_gt (L.q_pos x))
    calc
      L.Q x * a x = c * L.P x := hc.2 x
      _ = L.Q x * (c * M) := by rw [hx]; ring
  apply (le_div_iff₀ hM).2
  rw [← he]
  exact (hc.1 x).2

theorem rejection_attained (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, L.P x ≤ M * L.Q x) :
    ExactCorrection L (optimalAccept L M) (1 / M) := by
  constructor
  · intro x
    unfold optimalAccept
    exact ⟨div_nonneg (le_of_lt (L.p_pos x)) (le_of_lt (mul_pos hM (L.q_pos x))),
      (div_le_one (mul_pos hM (L.q_pos x))).2 (hb x)⟩
  · intro x
    unfold optimalAccept
    field_simp [ne_of_gt hM, ne_of_gt (L.q_pos x)]
    <;> ring

theorem correction_success (L : ProbabilityPair Ω) {a : Ω → ℝ} {c : ℝ}
    (hc : ExactCorrection L a c) : (∑ x, L.Q x * a x) = c := by
  calc
    (∑ x, L.Q x * a x) = ∑ x, c * L.P x :=
      Finset.sum_congr rfl (fun x _ => hc.2 x)
    _ = c := by rw [← Finset.mul_sum, L.p_sum, mul_one]

theorem accepted_nonneg (L : ProbabilityPair Ω) (x y : Ω) :
    0 ≤ accepted L x y := by
  unfold accepted flow
  exact div_nonneg
    (le_min (le_of_lt (mul_pos (L.p_pos x) (L.q_pos y)))
      (le_of_lt (mul_pos (L.p_pos y) (L.q_pos x)))) (le_of_lt (L.p_pos x))

theorem accepted_standard (L : ProbabilityPair Ω) (x y : Ω) :
    accepted L x y = L.Q y *
      min 1 ((L.P y * L.Q x) / (L.P x * L.Q y)) := by
  have hden := mul_pos (L.p_pos x) (L.q_pos y)
  by_cases h : L.P x * L.Q y ≤ L.P y * L.Q x
  · rw [accepted, flow, min_eq_left h,
      min_eq_left ((one_le_div hden).2 h)]
    field_simp [ne_of_gt (L.p_pos x)]
  · have h' : L.P y * L.Q x ≤ L.P x * L.Q y := le_of_lt (lt_of_not_ge h)
    rw [accepted, flow, min_eq_right h',
      min_eq_right ((div_le_one hden).2 h')]
    field_simp [ne_of_gt (L.p_pos x), ne_of_gt (L.q_pos y)]
    <;> ring

theorem accepted_le_proposal (L : ProbabilityPair Ω) (x y : Ω) :
    accepted L x y ≤ L.Q y := by
  apply (div_le_iff₀ (L.p_pos x)).2
  simpa [flow, mul_comm] using
    (min_le_left (L.P x * L.Q y) (L.P y * L.Q x))

theorem mh_rows (L : ProbabilityPair Ω) (x : Ω) :
    (∀ y, 0 ≤ mhKernel L x y) ∧ (∑ y, mhKernel L x y) = 1 := by
  have hrow : (∑ y, accepted L x y) ≤ 1 := by
    calc
      (∑ y, accepted L x y) ≤ ∑ y, L.Q y :=
        Finset.sum_le_sum (fun y _ => accepted_le_proposal L x y)
      _ = 1 := L.q_sum
  constructor
  · intro y
    unfold mhKernel
    split_ifs
    · linarith [accepted_nonneg L x y]
    · simpa using accepted_nonneg L x y
  · simp [mhKernel, Finset.sum_add_distrib]

theorem mh_stationary (L : ProbabilityPair Ω) (y : Ω) :
    (∑ x, L.P x * mhKernel L x y) = L.P y := by
  have hcancel : ∀ x z, L.P x * accepted L x z = flow L x z := by
    intro x z
    unfold accepted
    field_simp [ne_of_gt (L.p_pos x)]
  have hflow : (∑ x, flow L x y) = ∑ x, flow L y x := by
    apply Finset.sum_congr rfl
    intro x _
    simp [flow, min_comm]
  have hrow : L.P y * (∑ z, accepted L y z) = ∑ z, flow L y z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => hcancel y z)
  calc
    (∑ x, L.P x * mhKernel L x y) =
        (∑ x, flow L x y) + L.P y * (1 - ∑ z, accepted L y z) := by
      simp only [mhKernel, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun x _ => hcancel x y)]
      simp [mul_ite]
    _ = L.P y := by rw [hflow]; nlinarith

theorem accepted_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x)
    (y : Ω) : accepted L x y = L.P y / M := by
  have hmin : L.P y * L.Q x ≤ L.P x * L.Q y := by
    rw [hx]
    calc
      L.P y * L.Q x ≤ (M * L.Q y) * L.Q x :=
        mul_le_mul_of_nonneg_right (hb y) (le_of_lt (L.q_pos x))
      _ = (M * L.Q x) * L.Q y := by ring
  rw [accepted, flow, min_eq_right hmin, hx]
  field_simp [ne_of_gt hM, ne_of_gt (L.q_pos x)]
  <;> ring

theorem mh_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x) :
    mhKernel L x = mixture L.P x (1 - 1 / M) := by
  have hrow : (∑ z, accepted L x z) = 1 / M := by
    simp_rw [accepted_at_max L hM hb x hx]
    rw [← Finset.sum_div, L.p_sum]
  funext y
  rw [mhKernel, accepted_at_max L hM hb x hx, hrow]
  by_cases h : x = y
  · simp [mixture, delta, h]; ring
  · simp [mixture, delta, h]; ring

theorem advance_mixture (L : ProbabilityPair Ω) (x : Ω) (c : ℝ) (y : Ω) :
    advance (mhKernel L) (mixture L.P x c) y =
      c * mhKernel L x y + (1 - c) * L.P y := by
  unfold advance
  simp_rw [mixture, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdelta : (∑ z, delta x z * mhKernel L z y) = mhKernel L x y := by
    simp [delta]
  rw [hdelta, mh_stationary]

theorem mh_law_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x)
    (t : ℕ) : lawAfter (mhKernel L) x t = mixture L.P x ((1 - 1 / M) ^ t) := by
  induction t with
  | zero => funext y; simp [lawAfter, mixture]
  | succ t ih =>
      funext y
      change advance (mhKernel L) (lawAfter (mhKernel L) x t) y = _
      rw [ih, advance_mixture]
      have hxrow := congrFun (mh_at_max L hM hb x hx) y
      rw [hxrow]
      simp only [mixture, pow_succ]
      ring

theorem probability_le_one (L : ProbabilityPair Ω) (x : Ω) : L.P x ≤ 1 := by
  calc
    L.P x ≤ ∑ y, L.P y :=
      Finset.single_le_sum (fun y _ => le_of_lt (L.p_pos y)) (Finset.mem_univ x)
    _ = 1 := L.p_sum

theorem mixture_tv (L : ProbabilityPair Ω) (x : Ω) {c : ℝ} (hc : 0 ≤ c) :
    totalVariation (mixture L.P x c) L.P = c * (1 - L.P x) := by
  have hx : |mixture L.P x c x - L.P x| = c * (1 - L.P x) := by
    have he : mixture L.P x c x - L.P x = c * (1 - L.P x) := by
      simp [mixture, delta]; ring
    rw [he, abs_of_nonneg (mul_nonneg hc (sub_nonneg.mpr (probability_le_one L x)))]
  have hy : ∀ y ∈ (Finset.univ : Finset Ω).erase x,
      |mixture L.P x c y - L.P y| = c * L.P y := by
    intro y hmem
    have hne : x ≠ y := Ne.symm (Finset.mem_erase.mp hmem).1
    have he : mixture L.P x c y - L.P y = -(c * L.P y) := by
      simp [mixture, delta, hne]; ring
    rw [he, abs_neg, abs_of_nonneg (mul_nonneg hc (le_of_lt (L.p_pos y)))]
  have hs := Finset.sum_erase_add (s := (Finset.univ : Finset Ω))
    (f := fun y => |mixture L.P x c y - L.P y|) (Finset.mem_univ x)
  have hp := Finset.sum_erase_add (s := (Finset.univ : Finset Ω))
    (f := L.P) (Finset.mem_univ x)
  have hr : (∑ y ∈ (Finset.univ : Finset Ω).erase x,
      |mixture L.P x c y - L.P y|) = c * ∑ y ∈ (Finset.univ : Finset Ω).erase x, L.P y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hy
  rw [L.p_sum] at hp
  have hp' : (∑ y ∈ (Finset.univ : Finset Ω).erase x, L.P y) = 1 - L.P x := by
    linarith
  unfold totalVariation
  rw [← hs, hx, hr, hp']
  ring

theorem mh_tv_at_max (L : ProbabilityPair Ω) {M : ℝ} (hM : 0 < M)
    (hb : ∀ y, L.P y ≤ M * L.Q y) (x : Ω) (hx : L.P x = M * L.Q x)
    (t : ℕ) : totalVariation (lawAfter (mhKernel L) x t) L.P =
      (1 - L.P x) * (1 - 1 / M) ^ t := by
  rw [mh_law_at_max L hM hb x hx]
  have hnonneg : 0 ≤ 1 - 1 / M :=
    sub_nonneg.mpr ((div_le_one hM).2 (envelope_ge_one L hb))
  rw [mixture_tv L x (pow_nonneg hnonneg t)]
  ring

theorem importance_lower (L : ProbabilityPair Ω) {M : ℝ}
    (x : Ω) (hx : L.P x = M * L.Q x) : L.P x * M ≤ weightSecondMoment L := by
  have he : L.Q x * (L.P x / L.Q x) ^ 2 = L.P x * M := by
    rw [hx]
    field_simp [ne_of_gt (L.q_pos x)]
    <;> ring
  rw [← he]
  exact Finset.single_le_sum (fun y _ =>
    mul_nonneg (le_of_lt (L.q_pos y)) (sq_nonneg _)) (Finset.mem_univ x)

theorem importance_maxset_lower (L : ProbabilityPair Ω) {M : ℝ} (C : Finset Ω)
    (hC : ∀ x ∈ C, L.P x = M * L.Q x) :
    M * (∑ x ∈ C, L.P x) ≤ weightSecondMoment L := by
  have he : ∀ x ∈ C, L.Q x * (L.P x / L.Q x) ^ 2 = M * L.P x := by
    intro x hx
    rw [hC x hx]
    field_simp [ne_of_gt (L.q_pos x)]
    <;> ring
  calc
    M * (∑ x ∈ C, L.P x) = ∑ x ∈ C, L.Q x * (L.P x / L.Q x) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x hx => (he x hx).symm)
    _ ≤ weightSecondMoment L := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      intro x _ _
      exact mul_nonneg (le_of_lt (L.q_pos x)) (sq_nonneg _)

theorem model_envelope (L : ProbabilityPair Ω) (N : ℕ) (H : HaarYuleModel L N) :
    (∀ x, L.P x ≤ envelope N * L.Q x) ∧
    (∀ x, L.P x = envelope N * L.Q x ↔ Caterpillar (H.shape x)) := by
  constructor
  · intro x
    rw [← div_le_iff₀ (L.q_pos x), H.target x, H.proposal x]
    simpa [H.size x] using likelihood_le_envelope (H.shape x)
  · intro x
    rw [← div_eq_iff (ne_of_gt (L.q_pos x)), H.target x, H.proposal x]
    simpa [H.size x] using likelihood_eq_envelope_iff (H.shape x)

theorem model_optimal_rejection (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ExactCorrection L (optimalAccept L (envelope N)) (1 / envelope N) ∧
    ∀ (a : Ω → ℝ) (c : ℝ), ExactCorrection L a c → c ≤ 1 / envelope N := by
  have hb := (model_envelope L N H).1
  obtain ⟨x, hx⟩ := H.has_caterpillar
  have hmax := ((model_envelope L N H).2 x).mpr hx
  exact ⟨rejection_attained L (envelope_pos N) hb,
    fun a c hc => rejection_upper L (envelope_pos N) x hmax hc⟩

theorem model_mh_caterpillar (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) (x : Ω) (hx : Caterpillar (H.shape x)) (t : ℕ) :
    totalVariation (lawAfter (mhKernel L) x t) L.P =
      (1 - (2 : ℝ) ^ N /
        ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) *
      (1 - 1 / envelope N) ^ t := by
  have he : L.P x = (2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) := by
    rw [H.target x, yule_caterpillar_formula _ hx, H.size x]
  have hb := model_envelope L N H
  rw [mh_tv_at_max L (envelope_pos N) hb.1 x ((hb.2 x).mpr hx), he]

theorem model_importance_lower (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ((2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) * envelope N ≤
      weightSecondMoment L := by
  obtain ⟨x, hx⟩ := H.has_caterpillar
  have hmax := ((model_envelope L N H).2 x).mpr hx
  have he : L.P x = (2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) := by
    rw [H.target x, yule_caterpillar_formula _ hx, H.size x]
  simpa [he] using importance_lower L x hmax

theorem model_importance_explicit (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) :
    ((2 : ℝ) ^ N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) *
    ((2 : ℝ) ^ triangle N /
      ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) ≤
      weightSecondMoment L := by
  exact (mul_le_mul_of_nonneg_left (envelope_explicit_lower N) (by positivity)).trans
    (model_importance_lower L N H)

/-- The labelled caterpillar count is explicit classical background, not hidden in
the formal model: for `N+1 ≥ 2` it is `(N+1)!/2`. -/
theorem model_all_caterpillar_importance (L : ProbabilityPair Ω) (N : ℕ)
    (H : HaarYuleModel L N) (C : Finset Ω)
    (hC : ∀ x ∈ C, Caterpillar (H.shape x))
    (hcard : (C.card : ℝ) = (Nat.factorial (N + 1) : ℝ) / 2) :
    ((2 : ℝ) ^ N / (2 * (Nat.factorial N : ℝ))) * envelope N ≤
      weightSecondMoment L := by
  have hmass : (∑ x ∈ C, L.P x) =
      (2 : ℝ) ^ N / (2 * (Nat.factorial N : ℝ)) := by
    calc
      (∑ x ∈ C, L.P x) = ∑ _x ∈ C, (2 : ℝ) ^ N /
          ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [H.target x, yule_caterpillar_formula _ (hC x hx), H.size x]
      _ = (C.card : ℝ) * ((2 : ℝ) ^ N /
          ((Nat.factorial (N + 1) : ℝ) * (Nat.factorial N : ℝ))) := by
        simp
      _ = (2 : ℝ) ^ N / (2 * (Nat.factorial N : ℝ)) := by
        rw [hcard]
        field_simp [show (Nat.factorial (N + 1) : ℝ) ≠ 0 by positivity,
          show (Nat.factorial N : ℝ) ≠ 0 by positivity]
        <;> ring
  have hh : ∀ x ∈ C, L.P x = envelope N * L.Q x := by
    intro x hx
    exact ((model_envelope L N H).2 x).mpr (hC x hx)
  simpa [hmass, mul_comm] using importance_maxset_lower L C hh

end FiniteLaws
end HaarCorrection
