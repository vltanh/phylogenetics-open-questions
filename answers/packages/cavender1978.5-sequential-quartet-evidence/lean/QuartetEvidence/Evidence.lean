import QuartetEvidence.Model

set_option autoImplicit false

noncomputable section

namespace QuartetEvidence

theorem unit_mul {s t : ℝ} (hs : InUnit s) (ht : InUnit t) : InUnit (s*t) := by
  constructor
  · exact mul_nonneg hs.1 ht.1
  · calc
      s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs.2 ht.1
      _ ≤ 1 := by simpa using ht.2

theorem unit_square {s : ℝ} (hs : InUnit s) : InUnit (s^2) := by
  simpa [pow_two] using unit_mul hs hs

theorem null_plus_decomposition (s t u : ℝ) :
    8 * (nullLaw s t u).plus =
      (1-s^2)*(1-t^2) + (1-u)*(s-t)^2 := by
  simp only [nullLaw]
  ring

theorem null_minus_decomposition (s t u : ℝ) :
    8 * (nullLaw s t u).minus =
      (1-s^2)*(1-t^2) + (1-u)*(s+t)^2 := by
  simp only [nullLaw]
  ring

theorem null_signal (s t u : ℝ) :
    (nullLaw s t u).minus - (nullLaw s t u).plus = s*t*(1-u)/2 := by
  simp only [nullLaw]
  ring

theorem null_face_slack (s t u : ℝ) :
    1/2 - (3*(nullLaw s t u).plus + (nullLaw s t u).minus) =
      (s*t*(1-s*t) + u*(s^2+t^2-s*t))/2 := by
  simp only [nullLaw]
  ring

theorem null_law_in_triangle {s t u : ℝ}
    (hs : InUnit s) (ht : InUnit t) (hu : InUnit u) : Null (nullLaw s t u) := by
  have hs2 := unit_square hs
  have ht2 := unit_square ht
  have hst := unit_mul hs ht
  have hbase : 0 ≤ (1-s^2)*(1-t^2) :=
    mul_nonneg (sub_nonneg.mpr hs2.2) (sub_nonneg.mpr ht2.2)
  have hp : 0 ≤ (nullLaw s t u).plus := by
    have h := mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg (s-t))
    nlinarith only [hbase, h, null_plus_decomposition s t u]
  have hm : 0 ≤ (nullLaw s t u).minus := by
    have h := mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg (s+t))
    nlinarith only [hbase, h, null_minus_decomposition s t u]
  have horder : (nullLaw s t u).plus ≤ (nullLaw s t u).minus := by
    have h := mul_nonneg hst.1 (sub_nonneg.mpr hu.2)
    nlinarith only [h, null_signal s t u]
  have hquad : 0 ≤ s^2+t^2-s*t := by
    nlinarith [sq_nonneg (s-t), hst.1]
  have hface : 3*(nullLaw s t u).plus + (nullLaw s t u).minus ≤ 1/2 := by
    have h1 := mul_nonneg hst.1 (sub_nonneg.mpr hst.2)
    have h2 := mul_nonneg hu.1 hquad
    nlinarith only [h1, h2, null_face_slack s t u]
  refine ⟨⟨hp, hm, ?_, ?_⟩, horder, hface⟩
  · have hz : (nullLaw s t u).zero =
        1-(nullLaw s t u).plus-(nullLaw s t u).minus := rfl
    linarith
  · simp only [nullLaw]
    ring

theorem null_vertices :
    nullLaw 1 1 1 = vertexZero ∧
    nullLaw 0 0 0 = vertexBalanced ∧
    nullLaw 1 1 0 = vertexNegative := by
  norm_num [nullLaw, vertexZero, vertexBalanced, vertexNegative]

theorem vertex_zero_null : Null vertexZero := by
  norm_num [Null, Law, vertexZero]
theorem vertex_balanced_null : Null vertexBalanced := by
  norm_num [Null, Law, vertexBalanced]
theorem vertex_negative_null : Null vertexNegative := by
  norm_num [Null, Law, vertexNegative]

/-- Explicit convex coefficients. This is an exact hull certificate, not just containment. -/
theorem null_convex_coefficients (p : Triple) (hp : Null p) :
    0 ≤ 1-6*p.plus-2*p.minus ∧ 0 ≤ 8*p.plus ∧
    0 ≤ 2*(p.minus-p.plus) ∧
    (1-6*p.plus-2*p.minus) + 8*p.plus + 2*(p.minus-p.plus) = 1 ∧
    ∀ e : Triple, expectation p e =
      (1-6*p.plus-2*p.minus) * expectation vertexZero e +
      (8*p.plus) * expectation vertexBalanced e +
      (2*(p.minus-p.plus)) * expectation vertexNegative e := by
  rcases hp with ⟨⟨hpp, hpm, hpz, hsum⟩, hord, hface⟩
  refine ⟨by linarith, by positivity, by linarith, by ring, ?_⟩
  intro e
  simp only [expectation, vertexZero, vertexBalanced, vertexNegative]
  have hz : p.zero = 1-p.plus-p.minus := by linarith
  rw [hz]
  ring

theorem admissible_iff_universal (e : Triple) : Admissible e ↔ Universal e := by
  constructor
  · rintro ⟨hnon, hz, hbal, hneg⟩
    refine ⟨hnon, ?_⟩
    intro p hp
    rcases null_convex_coefficients p hp with ⟨h0, hb, hn, hsum, hrep⟩
    rw [hrep e]
    have h0e : expectation vertexZero e ≤ 1 := by
      simpa [expectation, vertexZero] using hz
    have hbe : expectation vertexBalanced e ≤ 1 := by
      simp only [expectation, vertexBalanced]
      linarith
    have hne : expectation vertexNegative e ≤ 1 := by
      simp only [expectation, vertexNegative]
      linarith
    have h01 := mul_le_mul_of_nonneg_left h0e h0
    have hb1 := mul_le_mul_of_nonneg_left hbe hb
    have hn1 := mul_le_mul_of_nonneg_left hne hn
    nlinarith only [h01, hb1, hn1, hsum]
  · rintro ⟨hnon, he⟩
    have h0 := he vertexZero vertex_zero_null
    have hb := he vertexBalanced vertex_balanced_null
    have hn := he vertexNegative vertex_negative_null
    simp only [expectation, vertexZero, vertexBalanced, vertexNegative] at h0 hb hn
    exact ⟨hnon, by linarith, by linarith, by linarith⟩

/-- It is enough to check the actual wrong-split three-parameter family. -/
theorem actual_family_iff (e : Triple) :
    (Nonnegative e ∧ ∀ s t u : ℝ, InUnit s → InUnit t → InUnit u →
      expectation (nullLaw s t u) e ≤ 1) ↔ Admissible e := by
  constructor
  · rintro ⟨hnon, h⟩
    have h0 := h 1 1 1 (by norm_num [InUnit]) (by norm_num [InUnit])
      (by norm_num [InUnit])
    have hb := h 0 0 0 (by norm_num [InUnit]) (by norm_num [InUnit])
      (by norm_num [InUnit])
    have hn := h 1 1 0 (by norm_num [InUnit]) (by norm_num [InUnit])
      (by norm_num [InUnit])
    norm_num [nullLaw, expectation] at h0 hb hn
    exact ⟨hnon, by linarith, by linarith, by linarith⟩
  · intro he
    refine ⟨he.1, ?_⟩
    intro s t u hs ht hu
    exact ((admissible_iff_universal e).mp he).2 _ (null_law_in_triangle hs ht hu)

theorem closed_frontier (e : Triple) (he : Admissible e) :
    Admissible ⟨8-e.minus-6*e.zero, e.minus, e.zero⟩ ∧
    e.plus ≤ 8-e.minus-6*e.zero := by
  rcases he with ⟨⟨hp, hm, hz⟩, hz1, hsum, hneg⟩
  refine ⟨⟨⟨by linarith, hm, hz⟩, hz1, by simp; linarith, hneg⟩, ?_⟩
  linarith

theorem frontier_undominated (e f : Triple)
    (he : e.plus+e.minus+6*e.zero = 8) (hf : Admissible f)
    (hp : e.plus ≤ f.plus) (hm : e.minus ≤ f.minus) (hz : e.zero ≤ f.zero) :
    e = f := by
  have hp' : e.plus = f.plus := by linarith [hf.2.2.1]
  have hm' : e.minus = f.minus := by linarith [hf.2.2.1]
  have hz' : e.zero = f.zero := by linarith [hf.2.2.1]
  cases e
  cases f
  simp_all

theorem correct_law_alternative {s t u : ℝ}
    (hs : InUnit s) (ht : InUnit t) (hu : InUnit u) :
    Alternative (alternativeLaw s t u) := by
  have h := null_law_in_triangle hs ht hu
  rcases h with ⟨⟨hp, hm, hz, hsum⟩, hord, hface⟩
  exact ⟨⟨hm, hp, hz, by simpa [alternativeLaw, add_comm] using hsum⟩,
    hord, by simpa [alternativeLaw, add_comm] using hface⟩

theorem wrong_observation_null {a b c d t : ℝ}
    (ha : InUnit a) (hb : InUnit b) (hc : InUnit c) (hd : InUnit d) (ht : InUnit t) :
    Null (observedLaw (spectrum13 a b c d t)) ∧
    Null (observedLaw (spectrum14 a b c d t)) := by
  rw [observed_wrong_split, observed_third_split]
  exact ⟨null_law_in_triangle (unit_mul ha hd) (unit_mul hb hc) (unit_square ht),
    null_law_in_triangle (unit_mul ha hd) (unit_mul hb hc) (by norm_num [InUnit])⟩

end QuartetEvidence
