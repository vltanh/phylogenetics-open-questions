module

public import SignedStar.Defs

@[expose] public section

namespace SignedStar
variable {α : Type*} [DecidableEq α]

@[simp] theorem starDist_self (x : Star α) : starDist x x = 0 := by
  simp [starDist]

theorem starDist_comm (x y : Star α) : starDist x y = starDist y x := by
  by_cases h : x.ray = y.ray
  · simp [starDist, h, abs_sub_comm]
  · simp [starDist, h, Ne.symm h, add_comm]

theorem starDist_triangle (x y z : Star α) :
    starDist x z ≤ starDist x y + starDist y z := by
  have hx := x.nonneg
  have hy := y.nonneg
  have hz := z.nonneg
  by_cases hxy : x.ray = y.ray
  · by_cases hyz : y.ray = z.ray
    · simp only [starDist, hxy, hyz, if_pos, eq_self_iff_true]
      exact abs_sub_le _ _ _
    · have hxz : x.ray ≠ z.ray := by simpa only [hxy] using hyz
      simp only [starDist, hxy, if_pos, hyz, if_neg, hxz]
      have h := le_abs_self (x.radius - y.radius)
      linarith
  · by_cases hyz : y.ray = z.ray
    · have hxz : x.ray ≠ z.ray := by simpa only [hyz] using hxy
      simp only [starDist, hxy, if_neg, hyz, if_pos, hxz]
      have h := neg_le_abs (y.radius - z.radius)
      linarith
    · by_cases hxz : x.ray = z.ray
      · simp only [starDist, hxy, if_neg, hyz, hxz, if_pos]
        exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      · simp only [starDist, hxy, hyz, hxz, if_neg]
        linarith

noncomputable instance : PseudoMetricSpace (Star α) where
  dist := starDist
  dist_self := starDist_self
  dist_comm := starDist_comm
  dist_triangle := starDist_triangle

@[simp] theorem dist_eq_starDist (x y : Star α) : dist x y = starDist x y := rfl

theorem starDist_eq_zero_iff (x y : Star α) : starDist x y = 0 ↔ samePoint x y := by
  have hx := x.nonneg
  have hy := y.nonneg
  by_cases h : x.ray = y.ray
  · simp [starDist, h, samePoint, sub_eq_zero]
  · simp only [starDist, h, if_false, samePoint, false_or]
    constructor
    · intro hz
      constructor <;> linarith
    · rintro ⟨he, hz⟩
      rw [hz] at he
      rw [hz, ← he]
      ring

variable {ι : Type*} [Fintype ι]

theorem objective_expansion (w : ι → ℝ) (v : ι → Star α) (x : Star α) :
    objective w v x = mass w * x.radius ^ 2 -
      2 * moment w v x.ray * x.radius + constant w v := by
  simp only [objective, mass, moment, constant, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x.ray = (v i).ray
  · simp only [starDist, h, if_pos, sq_abs]
    ring
  · simp only [starDist, h, if_neg]
    ring

private theorem quadratic_minimum {W B C x : ℝ} (hW : 0 < W) (hx : 0 ≤ x) :
    C - (max 0 B)^2 / W ≤ W*x^2 - 2*B*x+C := by
  by_cases hB : 0 ≤ B
  · rw [max_eq_right hB]
    have hs := sq_nonneg (W*x-B)
    have hd : (B ^ 2 / W) * W = B ^ 2 := div_mul_cancel₀ _ hW.ne'
    nlinarith
  · have hB' : B ≤ 0 := le_of_not_ge hB
    rw [max_eq_left hB']
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
    have h1 : 0 ≤ W*x^2 := mul_nonneg hW.le (sq_nonneg x)
    have h2 : B*x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB' hx
    linarith

private theorem quadratic_minimum_eq {W B C x : ℝ} (hW : 0 < W) (hx : 0 ≤ x) :
    (W*x^2 - 2*B*x+C = C - (max 0 B)^2 / W) ↔ x = max 0 B / W := by
  by_cases hB : 0 ≤ B
  · rw [max_eq_right hB]
    constructor
    · intro h
      apply (eq_div_iff hW.ne').mpr
      have hd : (B ^ 2 / W) * W = B ^ 2 := div_mul_cancel₀ _ hW.ne'
      have he : (W*x-B)^2 = 0 := by nlinarith
      nlinarith [sq_nonneg (W*x-B)]
    · intro h
      rw [h]
      field_simp
      ring
  · have hB' : B ≤ 0 := le_of_not_ge hB
    rw [max_eq_left hB']
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
    constructor
    · intro h
      have h2 : B*x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB' hx
      nlinarith [sq_nonneg x]
    · rintro rfl
      ring

noncomputable def candidate (w : ι → ℝ) (v : ι → Star α) (a : α)
    (hW : 0 < mass w) : Star α :=
  ⟨a, positiveMoment w v a / mass w,
    div_nonneg (le_max_left _ _) hW.le⟩

theorem candidate_value (w : ι → ℝ) (v : ι → Star α) (a : α)
    (hW : 0 < mass w) :
    objective w v (candidate w v a hW) =
      constant w v - (positiveMoment w v a)^2 / mass w := by
  rw [objective_expansion]
  exact (quadratic_minimum_eq hW (candidate w v a hW).nonneg).mpr rfl

theorem minimizer_iff (w : ι → ℝ) (v : ι → Star α) (hW : 0 < mass w)
    (x : Star α) :
    IsMinimizer w v x ↔
      x.radius = positiveMoment w v x.ray / mass w ∧
        ∀ a, positiveMoment w v a ≤ positiveMoment w v x.ray := by
  constructor
  · intro hmin
    have hval : objective w v x =
        constant w v - (positiveMoment w v x.ray)^2 / mass w := by
      apply le_antisymm
      · simpa only [candidate_value] using hmin (candidate w v x.ray hW)
      · rw [objective_expansion]
        exact quadratic_minimum hW x.nonneg
    constructor
    · rw [objective_expansion] at hval
      exact (quadratic_minimum_eq hW x.nonneg).mp hval
    · intro a
      have h := hmin (candidate w v a hW)
      rw [candidate_value, hval] at h
      have hs : (positiveMoment w v a)^2 ≤ (positiveMoment w v x.ray)^2 := by
        have hd : (positiveMoment w v a)^2 / mass w ≤
            (positiveMoment w v x.ray)^2 / mass w := by linarith
        exact (div_le_div_iff_of_pos_right hW).mp hd
      exact (sq_le_sq₀ (le_max_left _ _) (le_max_left _ _)).mp hs
  · rintro ⟨hx, hmax⟩ y
    have hval : objective w v x =
        constant w v - (positiveMoment w v x.ray)^2 / mass w := by
      rw [objective_expansion]
      exact (quadratic_minimum_eq hW x.nonneg).mpr hx
    rw [hval, objective_expansion]
    have hquad := quadratic_minimum (C := constant w v) hW y.nonneg
      (B := moment w v y.ray)
    have hs : (positiveMoment w v y.ray)^2 ≤ (positiveMoment w v x.ray)^2 :=
      (sq_le_sq₀ (le_max_left _ _) (le_max_left _ _)).mpr (hmax y.ray)
    have hd := (div_le_div_iff_of_pos_right hW).mpr hs
    dsimp only [positiveMoment] at hd ⊢
    linarith

theorem exists_minimizer [Fintype α] [Nonempty α] (w : ι → ℝ)
    (v : ι → Star α) (hW : 0 < mass w) : ∃ x, IsMinimizer w v x := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (positiveMoment w v)
    Finset.univ_nonempty
  refine ⟨candidate w v a hW, (minimizer_iff w v hW _).mpr ⟨rfl, ?_⟩⟩
  intro b
  exact ha b (Finset.mem_univ b)

theorem unique_ray_minimizer_iff (w : ι → ℝ) (v : ι → Star α)
    (hW : 0 < mass w) (a : α) (ha : 0 < moment w v a)
    (hstrict : ∀ b, b ≠ a → moment w v b < moment w v a) (x : Star α) :
    IsMinimizer w v x ↔ x.ray = a ∧ x.radius = moment w v a / mass w := by
  rw [minimizer_iff w v hW]
  have hpa : positiveMoment w v a = moment w v a := max_eq_right ha.le
  constructor
  · rintro ⟨hx, hm⟩
    have he : x.ray = a := by
      by_contra hn
      have hlt : positiveMoment w v x.ray < moment w v a :=
        max_lt_iff.mpr ⟨ha, hstrict x.ray hn⟩
      have hge := hm a
      rw [hpa] at hge
      linarith
    exact ⟨he, by simpa only [he, hpa] using hx⟩
  · rintro ⟨he, hx⟩
    rw [he, hpa]
    refine ⟨hx, ?_⟩
    intro b
    by_cases hb : b = a
    · rw [hb, hpa]
    · exact max_le ha.le (hstrict b hb).le

theorem zero_mass_minimizer_iff (w : ι → ℝ) (v : ι → Star α)
    (hW : mass w = 0) (x : Star α) :
    IsMinimizer w v x ↔ (∀ a, moment w v a ≤ 0) ∧
      moment w v x.ray * x.radius = 0 := by
  constructor
  · intro h
    have hx := h (⟨x.ray, 0, le_rfl⟩ : Star α)
    rw [objective_expansion, objective_expansion, hW] at hx
    have hx0 : 0 ≤ moment w v x.ray * x.radius := by nlinarith
    have hall : ∀ a, moment w v a ≤ 0 := by
      intro a
      by_contra hn
      have hpos : 0 < moment w v a := lt_of_not_ge hn
      let r := (moment w v x.ray * x.radius + 1) / moment w v a
      have hr : 0 ≤ r := div_nonneg (by linarith) hpos.le
      have hc := h (⟨a, r, hr⟩ : Star α)
      rw [objective_expansion, objective_expansion, hW] at hc
      have he : moment w v a * r = moment w v x.ray * x.radius + 1 := by
        dsimp only [r]
        exact mul_div_cancel₀ _ hpos.ne'
      dsimp only at hc
      nlinarith
    refine ⟨hall, ?_⟩
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg (hall x.ray) x.nonneg
    linarith
  · rintro ⟨hall, hx⟩ y
    rw [objective_expansion, objective_expansion, hW]
    have hy := mul_nonpos_of_nonpos_of_nonneg (hall y.ray) y.nonneg
    nlinarith

theorem negative_mass_no_minimizer (w : ι → ℝ) (v : ι → Star α)
    (hW : mass w < 0) (x : Star α) : ¬ IsMinimizer w v x := by
  intro hmin
  let B := moment w v x.ray
  let u := (2*|B|+1) / (-mass w)
  have hu : 0 < u := div_pos (by positivity) (by linarith)
  have he : mass w * u = -(2*|B|+1) := by
    have hne : -mass w ≠ 0 := by linarith
    have hh : (-mass w) * u = 2*|B|+1 := by
      dsimp only [u]
      exact mul_div_cancel₀ _ hne
    nlinarith
  have hn : mass w * x.radius ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hW.le x.nonneg
  have hb : -B ≤ |B| := neg_le_abs B
  have hfactor : mass w*u + 2*mass w*x.radius - 2*B < 0 := by nlinarith
  have hdec := mul_neg_of_pos_of_neg hu hfactor
  have hc := hmin (⟨x.ray, x.radius+u, by linarith [x.nonneg]⟩ : Star α)
  rw [objective_expansion, objective_expansion] at hc
  dsimp only at hc
  dsimp only [B] at hdec
  nlinarith

end SignedStar
