import GuaranteeComparison.MatrixBounds

noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator

namespace GuaranteeComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem offdiagMinimum_exists [Nontrivial ι] (B : Matrix ι ι ℝ) :
    ∃ r, IsOffdiagMinimum B r := by
  let pairs : Finset (ι × ι) := Finset.univ.offDiag
  have hp : pairs.Nonempty := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact ⟨(i, j), by simp [pairs, hij]⟩
  let values := pairs.image (fun p => B p.1 p.2)
  have hv : values.Nonempty := hp.image _
  refine ⟨values.min' hv, ?_, ?_⟩
  · intro i j hij
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨(i, j), by simp [pairs, hij], rfl⟩
  · obtain ⟨⟨i, j⟩, hpij, hval⟩ := Finset.mem_image.mp (Finset.min'_mem values hv)
    exact ⟨i, j, (Finset.mem_offDiag.mp hpij).2.2, hval⟩

theorem scales (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < lowerScale q ∧ 0 < upperScale q ∧ lowerScale q ≤ upperScale q := by
  have hmul : q * upperScale q = lowerScale q := by
    dsimp [lowerScale, upperScale]
    field_simp [hq0.ne']
    <;> ring
  have hl : 0 < lowerScale q := by dsimp [lowerScale]; linarith
  have hprod : 0 < q * upperScale q := by rw [hmul]; exact hl
  have hu : 0 < upperScale q := (mul_pos_iff_of_pos_left hq0).mp hprod
  refine ⟨hl, hu, ?_⟩
  by_contra h
  have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge h) hq0
  dsimp [lowerScale] at hmul hl hlt ⊢
  nlinarith [sq_nonneg (1 - q)]

theorem log_interval_iff (r y q : ℝ) (hr : 0 < r) (hy : 0 < y)
    (hq : 0 < q) :
    |Real.log y - Real.log r| ≤ -Real.log q ↔ q * r ≤ y ∧ y ≤ r / q := by
  have hqr : 0 < q * r := mul_pos hq hr
  have hrq : 0 < r / q := div_pos hr hq
  rw [abs_le]
  constructor
  · intro h
    constructor
    · apply (Real.log_le_log_iff hqr hy).mp
      rw [Real.log_mul hq.ne' hr.ne']
      linarith [h.1]
    · apply (Real.log_le_log_iff hy hrq).mp
      rw [Real.log_div hr.ne' hq.ne']
      linarith [h.2]
  · intro h
    have hl := (Real.log_le_log_iff hqr hy).mpr h.1
    have hu := (Real.log_le_log_iff hy hrq).mpr h.2
    rw [Real.log_mul hq.ne' hr.ne'] at hl
    rw [Real.log_div hr.ne' hq.ne'] at hu
    constructor <;> linarith

theorem box_iff_log (B : Matrix ι ι ℝ) (q : ℝ)
    (hB : SymmetricZero B) (hpos : ∀ i j, i ≠ j → 0 < B i j)
    (hq0 : 0 < q) (hq1 : q < 1) (E : Matrix ι ι ℝ) :
    AttesonBox B q E ↔ LogAtteson B q E := by
  have hup (r : ℝ) : upperScale q * r = r / q - r := by
    dsimp [upperScale]
    ring
  constructor
  · rintro ⟨hE, hbox⟩
    refine ⟨hE, ?_⟩
    intro i j hij
    have hl := (hbox i j).1
    have hu := (hbox i j).2
    have hlow : q * B i j ≤ B i j + E i j := by
      dsimp [lowerScale] at hl
      nlinarith
    have hhigh : B i j + E i j ≤ B i j / q := by
      rw [hup] at hu
      linarith
    have hy : 0 < B i j + E i j := (mul_pos hq0 (hpos i j hij)).trans_le hlow
    exact ⟨hy, (log_interval_iff _ _ _ (hpos i j hij) hy hq0).mpr ⟨hlow, hhigh⟩⟩
  · rintro ⟨hE, hlog⟩
    refine ⟨hE, ?_⟩
    intro i j
    by_cases hij : i = j
    · subst j
      simp [hB.2 i, hE.2 i]
    · obtain ⟨hy, hlog'⟩ := hlog i j hij
      obtain ⟨hl, hu⟩ := (log_interval_iff _ _ _ (hpos i j hij) hy hq0).mp hlog'
      constructor
      · dsimp [lowerScale]
        nlinarith
      · rw [hup]
        linarith

theorem upperCorner_mem (B : Matrix ι ι ℝ) (q : ℝ)
    (hB : SymmetricZero B) (hB0 : ∀ i j, 0 ≤ B i j)
    (hq0 : 0 < q) (hq1 : q < 1) :
    AttesonBox B q (upperScale q • B) := by
  obtain ⟨hl, hu, hlu⟩ := scales q hq0 hq1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    simp [hB.1 i j]
  · intro i
    simp [hB.2 i]
  · intro i j
    change -(lowerScale q * B i j) ≤ upperScale q * B i j ∧ _ ≤ _
    exact ⟨(neg_nonpos.mpr (mul_nonneg hl.le (hB0 i j))).trans
      (mul_nonneg hu.le (hB0 i j)), le_rfl⟩

theorem box_norm_bound (B E : Matrix ι ι ℝ) (q : ℝ)
    (hB0 : ∀ i j, 0 ≤ B i j) (hq0 : 0 < q) (hq1 : q < 1)
    (hE : AttesonBox B q E) : ‖E‖ ≤ outerRadius B q := by
  obtain ⟨hl, hu, hlu⟩ := scales q hq0 hq1
  have hdom : ∀ i j, |E i j| ≤ (upperScale q • B) i j := by
    intro i j
    apply abs_le.mpr
    constructor
    · have hc := mul_le_mul_of_nonneg_right hlu (hB0 i j)
      have he := (hE.2 i j).1
      change -(upperScale q * B i j) ≤ E i j
      linarith
    · exact (hE.2 i j).2
  calc
    ‖E‖ ≤ ‖upperScale q • B‖ := opNorm_le_of_abs_le _ _ hdom
    _ = outerRadius B q := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
      rfl

theorem box_subset_ball_iff (B : Matrix ι ι ℝ) (q b : ℝ)
    (hB : SymmetricZero B) (hB0 : ∀ i j, 0 ≤ B i j)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ E, AttesonBox B q E → SpectralBall b E) ↔ outerRadius B q ≤ b := by
  constructor
  · intro h
    have hc := (h _ (upperCorner_mem B q hB hB0 hq0 hq1)).2
    obtain ⟨_, hu, _⟩ := scales q hq0 hq1
    simpa [outerRadius, norm_smul, Real.norm_eq_abs, abs_of_pos hu] using hc
  · intro h E hE
    exact ⟨hE.1, (box_norm_bound B E q hB0 hq0 hq1 hE).trans h⟩

theorem ball_subset_box_iff (B : Matrix ι ι ℝ) (q r b : ℝ)
    (hB : SymmetricZero B) (hr : 0 < r) (hmin : IsOffdiagMinimum B r)
    (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 ≤ b) :
    (∀ E, SpectralBall b E → AttesonBox B q E) ↔ b ≤ innerRadius q r := by
  obtain ⟨hl, hu, hlu⟩ := scales q hq0 hq1
  constructor
  · intro h
    obtain ⟨i, j, hij, heq⟩ := hmin.2
    have hs : SpectralBall b (spike i j (-b)) := by
      refine ⟨spike_symmetricZero i j hij (-b), ?_⟩
      rw [spike_opNorm i j hij, abs_neg, abs_of_nonneg hb]
    have hc := (h _ hs).2 i j
    simp [spike, heq] at hc
    dsimp [innerRadius]
    linarith [hc.1]
  · intro hbsmall E hE
    refine ⟨hE.1, ?_⟩
    intro i j
    by_cases hij : i = j
    · subst j
      simp [hB.2 i, hE.1.2 i]
    · have hentry := (abs_entry_le_opNorm E i j).trans hE.2
      have hsmall : b ≤ lowerScale q * B i j :=
        hbsmall.trans (mul_le_mul_of_nonneg_left (hmin.1 i j hij) hl.le)
      have hupper : lowerScale q * B i j ≤ upperScale q * B i j :=
        mul_le_mul_of_nonneg_right hlu ((hr.trans_le (hmin.1 i j hij)).le)
      obtain ⟨heL, heU⟩ := abs_le.mp hentry
      exact ⟨by linarith, by linarith⟩

/-- A separating matrix can be chosen with strictly positive affinities below one. -/
theorem positive_spike_separator (B : Matrix ι ι ℝ) (q r b : ℝ)
    (hB : SymmetricZero B) (hr : 0 < r) (hmin : IsOffdiagMinimum B r)
    (hB1 : ∀ i j, i ≠ j → B i j < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hb : innerRadius q r < b) :
    ∃ E, SpectralBall b E ∧ PositiveAffinity B E ∧ ¬AttesonBox B q E := by
  obtain ⟨i, j, hij, heq⟩ := hmin.2
  let a := innerRadius q r
  let s := (a + min b r) / 2
  have ha0 : 0 < a := mul_pos (scales q hq0 hq1).1 hr
  have har : a < r := by dsimp [a, innerRadius, lowerScale]; nlinarith
  have hamin : a < min b r := lt_min hb har
  have hs0 : 0 < s := by dsimp [s]; linarith
  have has : a < s := by dsimp [s]; linarith
  have hsb : s ≤ b := by have := min_le_left b r; dsimp [s]; linarith
  have hsr : s < r := by have := min_le_right b r; dsimp [s]; linarith
  refine ⟨spike i j (-s), ?_, ?_, ?_⟩
  · refine ⟨spike_symmetricZero i j hij (-s), ?_⟩
    simpa [spike_opNorm i j hij, abs_of_pos hs0] using hsb
  · intro k l hkl
    by_cases hpair : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
    · have hval : B k l = r := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact heq
        · exact (hB.1 _ _).trans heq
      simp only [spike, if_pos hpair, hval]
      exact ⟨by linarith, by have := hB1 i j hij; rw [heq] at this; linarith⟩
    · simp only [spike, if_neg hpair, add_zero]
      exact ⟨hr.trans_le (hmin.1 k l hkl), hB1 k l hkl⟩
  · intro hbox
    have hl := (hbox.2 i j).1
    simp [spike, heq] at hl
    change a < s at has
    dsimp [a, innerRadius] at has
    linarith

theorem positive_ball_subset_box_iff (B : Matrix ι ι ℝ) (q r b : ℝ)
    (hB : SymmetricZero B) (hr : 0 < r) (hmin : IsOffdiagMinimum B r)
    (hB1 : ∀ i j, i ≠ j → B i j < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 ≤ b) :
    (∀ E, SpectralBall b E → PositiveAffinity B E → AttesonBox B q E) ↔
      b ≤ innerRadius q r := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨E, hs, hp, ha⟩ := positive_spike_separator B q r b hB hr hmin hB1
      hq0 hq1 (lt_of_not_ge hn)
    exact ha (h E hs hp)
  · intro h E hs _
    exact (ball_subset_box_iff B q r b hB hr hmin hq0 hq1 hb).mpr h E hs

/-- Failure of reverse containment persists strictly inside the Atteson box. -/
theorem strict_upper_separator (B : Matrix ι ι ℝ) (q b : ℝ)
    (hB : SymmetricZero B) (hpos : ∀ i j, i ≠ j → 0 < B i j)
    (hq0 : 0 < q) (hq1 : q < 1) (hb0 : 0 ≤ b) (hb : b < outerRadius B q) :
    ∃ t, 0 < t ∧ t < upperScale q ∧ StrictAttesonBox B q (t • B) ∧
      ¬SpectralBall b (t • B) := by
  obtain ⟨hl, hu, hlu⟩ := scales q hq0 hq1
  have hn : 0 < ‖B‖ := by
    by_contra h
    have hz : ‖B‖ = 0 := le_antisymm (le_of_not_gt h) (norm_nonneg B)
    simp [outerRadius, hz] at hb
    linarith
  let t := (upperScale q + b / ‖B‖) / 2
  have hratio0 : 0 ≤ b / ‖B‖ := div_nonneg hb0 hn.le
  have hratiolt : b / ‖B‖ < upperScale q :=
    (div_lt_iff₀ hn).mpr (by simpa [outerRadius, mul_comm] using hb)
  have ht0 : 0 < t := by dsimp [t]; linarith
  have htu : t < upperScale q := by dsimp [t]; linarith
  have htn : b < t * ‖B‖ := by
    have hid : t * ‖B‖ = (outerRadius B q + b) / 2 := by
      dsimp [t, outerRadius]
      field_simp [hn.ne']
      <;> ring
    rw [hid]
    linarith
  refine ⟨t, ht0, htu, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    simp [hB.1 i j]
  · intro i
    simp [hB.2 i]
  · intro i j hij
    have hBij := hpos i j hij
    change -(lowerScale q * B i j) < t * B i j ∧ t * B i j < upperScale q * B i j
    exact ⟨(neg_neg_of_pos (mul_pos hl hBij)).trans (mul_pos ht0 hBij),
      mul_lt_mul_of_pos_right htu hBij⟩
  · intro hs
    have hn' := hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hn'
    linarith

end GuaranteeComparison
