module

public import StarMoments.Defs

@[expose] public section

noncomputable section

namespace StarMoments

open scoped BigOperators

lemma pair_nonneg (k : ℕ) : 0 ≤ pairCount k := by
  rcases k with _ | k
  · norm_num [pairCount]
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [pairCount, Nat.cast_add, Nat.cast_one]
    nlinarith

lemma pair_pos (k : ℕ) (hk : 2 ≤ k) : 0 < pairCount k := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact mul_pos (by linarith : (0 : ℝ) < k) (by linarith : 0 < (k : ℝ) - 1)

lemma pair_mono {k n : ℕ} (hkn : k ≤ n) : pairCount k ≤ pairCount n := by
  have h : (k : ℝ) ≤ n := by exact_mod_cast hkn
  rcases k with _ | k
  · simpa [pairCount] using pair_nonneg n
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [pairCount, Nat.cast_add, Nat.cast_one] at *
    nlinarith

lemma four_nonneg (k : ℕ) : 0 ≤ fourCount k := by
  by_cases hk : k < 3
  · interval_cases k <;> norm_num [fourCount]
  · have h : (3 : ℝ) ≤ k := by exact_mod_cast (Nat.le_of_not_gt hk)
    have h₁ : 0 ≤ (k : ℝ) - 1 := by linarith
    have h₂ : 0 ≤ (k : ℝ) - 2 := by linarith
    have h₃ : 0 ≤ (k : ℝ) - 3 := by linarith
    unfold fourCount
    positivity

lemma four_factor (k : ℕ) : fourCount k = pairCount k * raySlope k := by
  unfold fourCount pairCount raySlope
  ring

lemma ray_gap (m : ℕ) :
    raySlope (m + 1) - raySlope m = 2 * ((m : ℝ) - 2) := by
  simp only [raySlope, Nat.cast_add, Nat.cast_one]
  ring

lemma ray_mono {k n : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    raySlope k ≤ raySlope n := by
  have h₁ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (k : ℝ) ≤ n := by exact_mod_cast hkn
  unfold raySlope
  nlinarith

lemma upper_vertex {k n : ℕ} (hn : 4 ≤ n) (hkn : k ≤ n) :
    fourCount k ≤ raySlope n * pairCount k := by
  by_cases hk : k < 3
  · have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have h₂ : 0 ≤ (n : ℝ) - 2 := by linarith
    have h₃ : 0 ≤ (n : ℝ) - 3 := by linarith
    interval_cases k <;> simp [fourCount, pairCount, raySlope]; positivity
  · rw [four_factor, mul_comm (raySlope n)]
    exact mul_le_mul_of_nonneg_left
      (ray_mono (Nat.le_of_not_gt hk) hkn) (pair_nonneg k)

/-- The key factorization makes every facet valid at every integer cardinality. -/
lemma lower_factor (m k : ℕ) :
    fourCount k - edgeSlope m * pairCount k + edgeOffset m =
      ((k : ℝ) - m) * ((k : ℝ) - m - 1) *
        ((k : ℝ)^2 + (2 * (m : ℝ) - 5) * k + ((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
  unfold fourCount pairCount edgeSlope edgeOffset
  ring

lemma lower_vertex (m k : ℕ) (hm : 3 ≤ m) :
    edgeSlope m * pairCount k - edgeOffset m ≤ fourCount k := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hconsecutive : 0 ≤ ((k : ℝ) - m) * ((k : ℝ) - m - 1) := by
    rcases le_or_gt k m with hkm | hkm
    · have h : (k : ℝ) ≤ m := by exact_mod_cast hkm
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h : (m : ℝ) + 1 ≤ k := by exact_mod_cast hkm
      exact mul_nonneg (by linarith) (by linarith)
  have hquadratic : 0 ≤
      ((k : ℝ)^2 + (2 * (m : ℝ) - 5) * k + ((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
    have h₁ : 0 ≤ 2 * (m : ℝ) - 5 := by linarith
    have h₂ : 0 ≤ (m : ℝ) - 1 := by linarith
    have h₃ : 0 ≤ (m : ℝ) - 2 := by linarith
    positivity
  have := mul_nonneg hconsecutive hquadratic
  rw [← lower_factor] at this
  linarith

lemma weighted_affine {r : ℕ} (w f : Fin r → ℝ) (a b : ℝ) :
    (∑ i, w i * (a * f i + b)) =
      a * (∑ i, w i * f i) + b * (∑ i, w i) := by
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

/-- Every finite cardinality mixture satisfies the displayed H-description. -/
theorem projection_halfspaces {n : ℕ} (hn : 4 ≤ n) {X Y : ℝ}
    (h : InProjection n X Y) : Halfspaces n X Y := by
  rcases h with ⟨r, w, k, hw, hsum, hk, hX, hY⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hX]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pair_nonneg _))
  · calc
      X = ∑ i, w i * pairCount (k i) := hX
      _ ≤ ∑ i, w i * pairCount n := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pair_mono (hk i)) (hw i)
      _ = pairCount n := by rw [← Finset.sum_mul, hsum, one_mul]
  · rw [hY]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (four_nonneg _))
  · calc
      Y = ∑ i, w i * fourCount (k i) := hY
      _ ≤ ∑ i, w i * (raySlope n * pairCount (k i) + 0) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (by simpa using upper_vertex hn (hk i)) (hw i)
      _ = raySlope n * X := by rw [weighted_affine, ← hX]; ring
  · intro m hm hmn
    calc
      edgeSlope m * X - edgeOffset m =
          ∑ i, w i * (edgeSlope m * pairCount (k i) + (-edgeOffset m)) := by
        rw [weighted_affine, ← hX, hsum]
        ring
      _ ≤ ∑ i, w i * fourCount (k i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (by simpa using lower_vertex m (k i) hm) (hw i)
      _ = Y := hY.symm

lemma slope_cover : ∀ n : ℕ, 4 ≤ n → ∀ R : ℝ,
    0 ≤ R → R ≤ raySlope n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ raySlope m ≤ R ∧ R ≤ raySlope (m + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro R hR hRn
    exact ⟨3, by omega, by omega, by simpa [raySlope] using hR, hRn⟩
  | succ n hn ih =>
    intro R hR hRn
    by_cases h : R ≤ raySlope n
    · rcases ih R hR h with ⟨m, hm, hmn, hmR, hRm⟩
      exact ⟨m, hm, by omega, hmR, hRm⟩
    · exact ⟨n, by omega, by omega, le_of_lt (lt_of_not_ge h), hRn⟩

lemma weight_algebra (m : ℕ) (hm : 3 ≤ m) (X Y : ℝ) :
    X = leftWeight m X Y * pairCount m + rightWeight m X Y * pairCount (m + 1) ∧
    Y = leftWeight m X Y * fourCount m + rightWeight m X Y * fourCount (m + 1) ∧
    leftWeight m X Y + rightWeight m X Y =
      (edgeSlope m * X - Y) / edgeOffset m := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
  have hmp : (m : ℝ) + 1 ≠ 0 := by linarith
  simp only [leftWeight, rightWeight, ray_gap]
  simp only [pairCount, fourCount, raySlope, edgeSlope, edgeOffset,
    Nat.cast_add, Nat.cast_one]
  constructor
  · field_simp [hm0, hm1, hm2, hmp]; ring
  constructor <;> field_simp [hm0, hm1, hm2, hmp] <;> ring

/-- `thm:polygon` Adjacent rays yield explicit barycentric weights. -/
theorem halfspaces_certificate {n : ℕ} (hn : 4 ≤ n) {X Y : ℝ}
    (h : Halfspaces n X Y) : Nonempty (FanCertificate n X Y) := by
  rcases h with ⟨hX, hXN, hY, hYX, hlower⟩
  by_cases hzero : X = 0
  · have hYzero : Y = 0 := by rw [hzero] at hYX; nlinarith
    exact ⟨{
      m := 3, lower := by omega, upper := by omega,
      a := 0, b := 0, a_nonneg := le_rfl, b_nonneg := le_rfl,
      total_le := by norm_num,
      pair_eq := by simp [hzero], four_eq := by simp [hYzero] }⟩
  have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hzero)
  have hR : 0 ≤ Y / X := div_nonneg hY hX
  have hRN : Y / X ≤ raySlope n := (div_le_iff₀ hXpos).2 hYX
  rcases slope_cover n hn (Y / X) hR hRN with ⟨m, hm, hmn, hmR, hRm⟩
  have hleft : 0 ≤ raySlope (m + 1) * X - Y :=
    sub_nonneg.mpr ((div_le_iff₀ hXpos).1 hRm)
  have hright : 0 ≤ Y - raySlope m * X :=
    sub_nonneg.mpr ((le_div_iff₀ hXpos).1 hmR)
  have hmR' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hgap : 0 < raySlope (m + 1) - raySlope m := by rw [ray_gap]; linarith
  have hA : 0 < pairCount m := pair_pos m (by omega)
  have hB : 0 < pairCount (m + 1) := pair_pos (m + 1) (by omega)
  have hC : 0 < edgeOffset m := by
    have hm0 : (0 : ℝ) < m := by linarith
    have hm1 : 0 < (m : ℝ) - 1 := by linarith
    have hm2 : 0 < (m : ℝ) - 2 := by linarith
    unfold edgeOffset
    positivity
  rcases weight_algebra m hm X Y with ⟨hpair, hfour, hsum⟩
  refine ⟨{
    m := m, lower := hm, upper := hmn,
    a := leftWeight m X Y, b := rightWeight m X Y,
    a_nonneg := div_nonneg hleft (mul_nonneg hA.le hgap.le),
    b_nonneg := div_nonneg hright (mul_nonneg hB.le hgap.le),
    total_le := ?_, pair_eq := hpair, four_eq := hfour }⟩
  rw [hsum]
  apply (div_le_iff₀ hC).2
  have := hlower m hm hmn
  linarith

/-- `thm:polygon` Each fan certificate yields a mixture. -/
theorem certificate_projection {n : ℕ} {X Y : ℝ}
    (c : FanCertificate n X Y) : InProjection n X Y := by
  refine ⟨3, ![1 - c.a - c.b, c.a, c.b], ![0, c.m, c.m + 1], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ 1 - c.a - c.b
      linarith [c.total_le]
    · exact c.a_nonneg
    · exact c.b_nonneg
  · simp [Fin.sum_univ_succ]
  · intro i
    fin_cases i
    · exact Nat.zero_le n
    · exact Nat.le_of_lt c.upper
    · exact c.upper
  · simpa [Fin.sum_univ_succ, pairCount] using c.pair_eq
  · simpa [Fin.sum_univ_succ, fourCount] using c.four_eq

/-- `thm:polygon` Cardinality mixtures have an exact halfspace description. -/
theorem projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    InProjection n X Y ↔ Halfspaces n X Y := by
  constructor
  · exact projection_halfspaces hn
  · intro h
    rcases halfspaces_certificate hn h with ⟨c⟩
    exact certificate_projection c

/-- `cor:small` The normalized quartet projection. -/
theorem normalized_four (x y : ℝ) :
    NormalizedProjection 4 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧ 2 * x - 1 ≤ y := by
  rw [NormalizedProjection, projection_iff_halfspaces (by omega)]
  unfold Halfspaces
  simp only [pairCount, fourCount, raySlope]
  norm_num only
  constructor
  · rintro ⟨hx, hx1, hy, hyx, hm⟩
    have h3 := hm 3 (by omega) (by omega)
    norm_num [edgeSlope, edgeOffset] at h3
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hx1, hy, hyx, hline⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro m hm hmn
    have : m = 3 := by omega
    subst m
    norm_num [edgeSlope, edgeOffset]
    linarith

/-- `cor:small` The normalized quintet projection. -/
theorem normalized_five (x y : ℝ) :
    NormalizedProjection 5 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧
      (2 / 3 : ℝ) * x - 1 / 5 ≤ y ∧ 2 * x - 1 ≤ y := by
  rw [NormalizedProjection, projection_iff_halfspaces (by omega)]
  unfold Halfspaces
  simp only [pairCount, fourCount, raySlope]
  norm_num only
  constructor
  · rintro ⟨hx, hx1, hy, hyx, hm⟩
    have h3 := hm 3 (by omega) (by omega)
    have h4 := hm 4 (by omega) (by omega)
    norm_num [edgeSlope, edgeOffset] at h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hx1, hy, hyx, hline3, hline4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro m hm hmn
    have : m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl <;> norm_num [edgeSlope, edgeOffset] <;> linarith

end StarMoments
