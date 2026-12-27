import CorrelatedToB.Programs

namespace CorrelatedToB

theorem mix_differences (a b q r t : ℝ) :
    cutMix a b q r t 0 - cutMix a b q r t 1 = t * a - (1 - t) * b ∧
    cutMix a b q r t 0 - cutMix a b q r t 2 = t * a ∧
    cutMix a b q r t 1 - cutMix a b q r t 2 = (1 - t) * b := by
  dsimp [cutMix]
  constructor
  · ring
  constructor <;> ring

theorem noncut_mix_iff (a b q r t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    Noncut (cutMix a b q r t) ↔ t * a ≠ (1 - t) * b := by
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := mix_differences a b q r t
  have hta : t * a ≠ 0 := mul_ne_zero (ne_of_gt ht₀) ha
  have htb : (1 - t) * b ≠ 0 := mul_ne_zero (ne_of_gt (sub_pos.mpr ht₁)) hb
  constructor
  · intro h he
    apply h.1
    linarith
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro he
      apply h
      linarith
    · intro he
      apply hta
      linarith
    · intro he
      apply htb
      linarith

/-- Two different strict-cut components admit at most one interior cut mixture. -/
theorem unique_bad_mixing (a b q r s t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hs₀ : 0 < s) (hs₁ : s < 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hs : ¬ Noncut (cutMix a b q r s))
    (ht : ¬ Noncut (cutMix a b q r t)) : s = t := by
  have hs' : s * a = (1 - s) * b := by
    by_contra hn
    exact hs ((noncut_mix_iff a b q r s ha hb hs₀ hs₁).mpr hn)
  have ht' : t * a = (1 - t) * b := by
    by_contra hn
    exact ht ((noncut_mix_iff a b q r t ha hb ht₀ ht₁).mpr hn)
  have hab : a + b ≠ 0 := by
    intro he
    have ha' : a = -b := by linarith
    rw [ha'] at hs'
    apply hb
    nlinarith
  have he : (a + b) * (s - t) = 0 := by nlinarith
  have hz : s - t = 0 := (mul_eq_zero.mp he).resolve_left hab
  linarith

theorem first_choice_gap (a b q r δ : ℝ) (hδ : 0 ≤ δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) (hab : δ ≤ |a - 2 * b|) :
    GapAtLeast (cutMix a b q r (1 / 3)) (δ / 3) := by
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := mix_differences a b q r (1 / 3)
  have e₀₁ : (1 / 3 : ℝ) * a - (1 - 1 / 3) * b = (a - 2 * b) / 3 := by ring
  have e₀₂ : (1 / 3 : ℝ) * a = a / 3 := by ring
  have e₁₂ : (1 - 1 / 3 : ℝ) * b = (2 * b) / 3 := by ring
  unfold GapAtLeast
  rw [h₀₁, h₀₂, h₁₂, e₀₁, e₀₂, e₁₂]
  norm_num [abs_div, abs_mul]
  constructor
  · linarith
  constructor <;> linarith

theorem second_choice_gap (a b q r δ : ℝ) (hδ : 0 ≤ δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) (hab : δ ≤ |2 * a - b|) :
    GapAtLeast (cutMix a b q r (2 / 3)) (δ / 3) := by
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := mix_differences a b q r (2 / 3)
  have e₀₁ : (2 / 3 : ℝ) * a - (1 - 2 / 3) * b = (2 * a - b) / 3 := by ring
  have e₀₂ : (2 / 3 : ℝ) * a = (2 * a) / 3 := by ring
  have e₁₂ : (1 - 2 / 3 : ℝ) * b = b / 3 := by ring
  unfold GapAtLeast
  rw [h₀₁, h₀₂, h₁₂, e₀₁, e₀₂, e₁₂]
  norm_num [abs_div, abs_mul]
  constructor
  · linarith
  constructor <;> linarith

/-- A uniform constructive certificate: one of two fixed inheritance weights
has three pairwise CF gaps at least one third of the smaller component gap. -/
theorem two_choice_gap (a b q r δ : ℝ) (hδ : 0 ≤ δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) :
    GapAtLeast (cutMix a b q r (1 / 3)) (δ / 3) ∨
      GapAtLeast (cutMix a b q r (2 / 3)) (δ / 3) := by
  by_cases hfirst : δ ≤ |a - 2 * b|
  · exact Or.inl (first_choice_gap a b q r δ hδ ha hb hfirst)
  · have hsecond : δ ≤ |2 * a - b| := by
      by_contra hn
      have h₁ := abs_lt.mp (lt_of_not_ge hfirst)
      have h₂ := abs_lt.mp (lt_of_not_ge hn)
      rcases le_total 0 a with hpos | hneg
      · rw [abs_of_nonneg hpos] at ha
        nlinarith [h₁.1, h₂.2]
      · rw [abs_of_nonpos hneg] at ha
        nlinarith [h₁.2, h₂.1]
    exact Or.inr (second_choice_gap a b q r δ hδ ha hb hsecond)

theorem positive_gap_noncut (v : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : GapAtLeast v δ) : Noncut v := by
  refine ⟨?_, ?_, ?_⟩
  · intro he; have := h.1; rw [he, sub_self, abs_zero] at this; linarith
  · intro he; have := h.2.1; rw [he, sub_self, abs_zero] at this; linarith
  · intro he; have := h.2.2; rw [he, sub_self, abs_zero] at this; linarith

theorem separation_nonzero {σ : Type*} (P : Fin 3 → MvPolynomial σ ℝ)
    (θ : σ → ℝ) (h : Noncut (fun i => MvPolynomial.eval θ (P i))) :
    separationPolynomial P ≠ 0 := by
  intro he
  have hz := congrArg (MvPolynomial.eval θ) he
  simp only [separationPolynomial, map_mul, map_sub, map_zero] at hz
  have h₀₁ := sub_ne_zero.mpr h.1
  have h₀₂ := sub_ne_zero.mpr h.2.1
  have h₁₂ := sub_ne_zero.mpr h.2.2
  exact (mul_ne_zero (mul_ne_zero h₀₁ h₀₂) h₁₂) hz

/-- A nonzero polynomial is certified by two concrete evaluations of finite
programs. No generic-separation or network-identifiability premise is assumed. -/
theorem finite_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ₁ θ₂ : σ → ℝ) (a b q r δ : ℝ) (hδ : 0 < δ)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|)
    (h₁ : ∀ i, value θ₁ (P i) = cutMix a b q r (1 / 3) i)
    (h₂ : ∀ i, value θ₂ (P i) = cutMix a b q r (2 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  have hthird : 0 < δ / 3 := by linarith
  rcases two_choice_gap a b q r δ (le_of_lt hδ) ha hb with hgap | hgap
  · apply separation_nonzero _ θ₁
    have he : (fun i => MvPolynomial.eval θ₁ (polynomial (P i))) =
        cutMix a b q r (1 / 3) := by
      funext i
      rw [program_polynomial, h₁]
    rw [he]
    exact positive_gap_noncut _ _ hthird hgap
  · apply separation_nonzero _ θ₂
    have he : (fun i => MvPolynomial.eval θ₂ (polynomial (P i))) =
        cutMix a b q r (2 / 3) := by
      funext i
      rw [program_polynomial, h₂]
    rw [he]
    exact positive_gap_noncut _ _ hthird hgap


/-- A matching CF at least 3/4 gives the explicit positive excess needed in
our network witness. The displayed hypotheses, including normalization, are
exactly those used in the paper. -/
theorem long_cut_excess (p q : ℝ) (hp : (3 / 4 : ℝ) ≤ p) (hp₁ : p ≤ 1)
    (hs : p + 2 * q = 1) : (5 / 8 : ℝ) ≤ p - q ∧ p - q ≤ 1 := by
  constructor <;> linarith

/-- One fixed inheritance weight suffices once both component excesses lie
in the long-cut witness range. The lower bound is independent of correlation. -/
theorem bounded_gap (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1) :
    GapAtLeast (cutMix a b q r (1 / 3)) (1 / 12) := by
  obtain ⟨h₀₁, h₀₂, h₁₂⟩ := mix_differences a b q r (1 / 3)
  unfold GapAtLeast
  rw [h₀₁, h₀₂, h₁₂]
  have he : (1 / 3 : ℝ) * a - (1 - 1 / 3) * b ≤ 0 := by linarith
  have ha : 0 ≤ (1 / 3 : ℝ) * a := by linarith
  have hb : 0 ≤ (1 - 1 / 3 : ℝ) * b := by linarith
  rw [abs_of_nonpos he, abs_of_nonneg ha, abs_of_nonneg hb]
  constructor
  · linarith
  constructor <;> linarith

/-- A single explicit boundary evaluation certifies generic separation for
finite correlated programs; no genericity or identifiability is a premise. -/
theorem uniform_noncut_certificate {σ : Type*} (P : Fin 3 → Program σ)
    (θ : σ → ℝ) (a b q r : ℝ)
    (ha₀ : (5 / 8 : ℝ) ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (5 / 8 : ℝ) ≤ b) (hb₁ : b ≤ 1)
    (h : ∀ i, value θ (P i) = cutMix a b q r (1 / 3) i) :
    separationPolynomial (fun i => polynomial (P i)) ≠ 0 := by
  apply separation_nonzero _ θ
  have he : (fun i => MvPolynomial.eval θ (polynomial (P i))) =
      cutMix a b q r (1 / 3) := by
    funext i
    rw [program_polynomial, h]
  rw [he]
  exact positive_gap_noncut _ _ (by norm_num)
    (bounded_gap a b q r ha₀ ha₁ hb₀ hb₁)

end CorrelatedToB
