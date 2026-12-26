import TropicalLineSearch.Defs

namespace TropicalLineSearch
open Set

theorem loss_expansion {ι : Type*} (s : Finset ι) (w y z : ι → ℝ) (scale : ℝ) :
    weightedLoss s w y z scale = dot s w y y - 2 * scale * dot s w y z +
      scale ^ 2 * dot s w z z := by
  simp only [weightedLoss, dot, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem affine_dot {ι : Type*} (s : Finset ι) (w y slope intercept : ι → ℝ) (t : ℝ) :
    dot s w y (fun i => slope i * t + intercept i) =
      dot s w y slope * t + dot s w y intercept := by
  simp only [dot, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem affine_square {ι : Type*} (s : Finset ι) (w slope intercept : ι → ℝ) (t : ℝ) :
    dot s w (fun i => slope i * t + intercept i) (fun i => slope i * t + intercept i) =
      dot s w slope slope * t ^ 2 + 2 * dot s w slope intercept * t +
        dot s w intercept intercept := by
  simp only [dot, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem affine_profile {ι : Type*} (s : Finset ι) (w y slope intercept : ι → ℝ) (t : ℝ) :
    profile (dot s w y y) (dot s w y (fun i => slope i * t + intercept i))
      (dot s w (fun i => slope i * t + intercept i) (fun i => slope i * t + intercept i)) =
      dot s w y y - ratio (dot s w y slope) (dot s w y intercept)
        (dot s w slope slope) (dot s w slope intercept) (dot s w intercept intercept) t := by
  rw [affine_dot, affine_square]
  rfl

theorem weighted_square_positive {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 < z i)
    (hsupport : ∃ i ∈ s, 0 < w i) : 0 < dot s w z z := by
  unfold dot
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (mul_nonneg (hw i hi) (hz i hi).le) (hz i hi).le
  · obtain ⟨i, hi, hwi⟩ := hsupport
    exact ⟨i, hi, mul_pos (mul_pos hwi (hz i hi)) (hz i hi)⟩

theorem weighted_data_dichotomy {ι : Type*} (s : Finset ι) (w y z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hz : ∀ i ∈ s, 0 < z i) :
    (dot s w y y = 0 ∧ dot s w y z = 0) ∨ 0 < dot s w y z := by
  classical
  by_cases hp : ∃ i ∈ s, 0 < w i * y i
  · right
    unfold dot
    apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (mul_nonneg (hw i hi) (hy i hi)) (hz i hi).le
    · obtain ⟨i, hi, hwi⟩ := hp
      exact ⟨i, hi, mul_pos hwi (hz i hi)⟩
  · have hzero : ∀ i ∈ s, w i * y i = 0 := by
      intro i hi
      apply le_antisymm
      · exact le_of_not_gt (fun h => hp ⟨i, hi, h⟩)
      · exact mul_nonneg (hw i hi) (hy i hi)
    left
    constructor <;> unfold dot <;> apply Finset.sum_eq_zero <;>
      intro i hi <;> rw [hzero i hi, zero_mul]

theorem zero_data_profile (Q t c d e : ℝ) :
    profile 0 0 Q = 0 ∧ ratio 0 0 c d e t = 0 := by
  simp [profile, ratio]

theorem zero_data_positive_loss (Q scale : ℝ) (hQ : 0 < Q) (hscale : 0 < scale) :
    0 < scale ^ 2 * Q := by
  positivity

theorem completed_square (C P Q scale : ℝ) (hQ : Q ≠ 0) :
    C - 2 * scale * P + scale ^ 2 * Q =
      profile C P Q + Q * (scale - P / Q) ^ 2 := by
  unfold profile
  field_simp [hQ]
  <;> ring

theorem positive_scale_optimum (C P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) :
    0 < P / Q ∧ (∀ scale : ℝ, profile C P Q ≤ C - 2 * scale * P + scale ^ 2 * Q) ∧
      (C - 2 * (P / Q) * P + (P / Q) ^ 2 * Q = profile C P Q) := by
  refine ⟨div_pos hP hQ, ?_, ?_⟩
  · intro scale
    rw [completed_square C P Q scale (ne_of_gt hQ)]
    exact le_add_of_nonneg_right (mul_nonneg hQ.le (sq_nonneg _))
  · rw [completed_square C P Q (P / Q) (ne_of_gt hQ)]
    simp

theorem unique_scale_optimum (C P Q scale : ℝ) (hQ : 0 < Q) :
    C - 2 * scale * P + scale ^ 2 * Q = profile C P Q ↔ scale = P / Q := by
  rw [completed_square C P Q scale (ne_of_gt hQ)]
  constructor
  · intro h
    have hm : Q * (scale - P / Q) ^ 2 = 0 := by linarith
    have hs : (scale - P / Q) ^ 2 = 0 :=
      (mul_eq_zero.mp hm).resolve_left (ne_of_gt hQ)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h
    simp [h]

theorem scale_invariance (C P Q scale : ℝ) (hs : scale ≠ 0) :
    profile C (scale * P) (scale ^ 2 * Q) = profile C P Q := by
  unfold profile
  by_cases hQ : Q = 0
  · simp [hQ]
  · field_simp [hs, hQ]
    <;> ring

theorem shift_obstruction :
    profile 9 9 9 = 0 ∧ profile 9 14 22 = (1 : ℝ) / 11 := by
  norm_num [profile]

theorem normalized_positive (u v t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    0 < normalizedCoord u v t := by
  unfold normalizedCoord
  by_cases ht : 0 ≤ t
  · rw [max_eq_right ht]
    have := le_max_left (u + t) v
    linarith
  · rw [max_eq_left (le_of_not_ge ht)]
    have := le_max_right (u + t) v
    linarith

theorem normalized_upper (u v H t : ℝ) (hu : u ≤ H) (hv : v ≤ H) :
    normalizedCoord u v t ≤ H := by
  unfold normalizedCoord
  have ht := le_max_right (0 : ℝ) t
  have h0 := le_max_left (0 : ℝ) t
  have h : max (u + t) v ≤ H + max 0 t := max_le (by linarith) (by linarith)
  linarith

theorem normalized_attains {ι : Type*} (u v : ι → ℝ) (H t : ℝ)
    (hu : ∀ i, u i ≤ H) (hv : ∀ i, v i ≤ H)
    (huatt : ∃ i, u i = H) (hvatt : ∃ i, v i = H) :
    ∃ i, normalizedCoord (u i) (v i) t = H := by
  by_cases ht : 0 ≤ t
  · obtain ⟨i, hi⟩ := huatt
    refine ⟨i, le_antisymm (normalized_upper _ _ _ _ (hu i) (hv i)) ?_⟩
    unfold normalizedCoord
    rw [max_eq_right ht, hi]
    have := le_max_left (H + t) (v i)
    linarith
  · obtain ⟨i, hi⟩ := hvatt
    refine ⟨i, le_antisymm (normalized_upper _ _ _ _ (hu i) (hv i)) ?_⟩
    unfold normalizedCoord
    rw [max_eq_left (le_of_not_ge ht), hi, sub_zero]
    exact le_max_right _ _

theorem threshold_bounds {ι : Type*} (u v : ι → ℝ) (H l r : ℝ)
    (hu : ∀ i, u i ≤ H) (hv : ∀ i, v i ≤ H)
    (huatt : ∃ i, u i = H) (hvatt : ∃ i, v i = H)
    (hl : ∀ i, l ≤ v i - u i) (hr : ∀ i, v i - u i ≤ r) :
    l ≤ 0 ∧ 0 ≤ r := by
  obtain ⟨i, hi⟩ := huatt
  obtain ⟨j, hj⟩ := hvatt
  constructor
  · have h := hl i
    have hvi := hv i
    rw [hi] at h
    linarith
  · have h := hr j
    have huj := hu j
    rw [hj] at h
    linarith

theorem normalized_left (u v t : ℝ) (ht : t ≤ 0) (huv : t ≤ v - u) :
    normalizedCoord u v t = v := by
  simp only [normalizedCoord, max_eq_left ht, sub_zero]
  exact max_eq_right (by linarith)

theorem normalized_right (u v t : ℝ) (ht : 0 ≤ t) (huv : v - u ≤ t) :
    normalizedCoord u v t = u := by
  rw [normalizedCoord, max_eq_right ht, max_eq_left (show v ≤ u + t by linarith)]
  ring

theorem affine_regime (u v t : ℝ) (active normalized : Bool)
    (ha : if active then v ≤ u + t else u + t ≤ v)
    (hn : if normalized then 0 ≤ t else t ≤ 0) :
    normalizedCoord u v t = affineCoord u v active normalized t := by
  cases active <;> cases normalized <;>
    simp_all [normalizedCoord, affineCoord, max_eq_left, max_eq_right] <;> ring

theorem raw_affine_regime (u v t : ℝ) (active : Bool)
    (ha : if active then v ≤ u + t else u + t ≤ v) :
    rawCoord u v t = affineCoord u v active false t := by
  cases active <;> simp_all [rawCoord, affineCoord] <;> ring

theorem max_three_point (a b c d e f t : ℝ)
    (ha : a ≤ max b c) (hd : d ≤ max e f) :
    max (a + t) d ≤ max (max (b + t) e) (max (c + t) f) := by
  apply max_le
  · rcases le_max_iff.mp ha with hab | hac
    · exact (le_max_of_le_left (add_le_add_left hab t)).trans (le_max_left _ _)
    · exact (le_max_of_le_left (add_le_add_left hac t)).trans (le_max_right _ _)
  · rcases le_max_iff.mp hd with hde | hdf
    · exact (le_max_of_le_right hde).trans (le_max_left _ _)
    · exact (le_max_of_le_right hdf).trans (le_max_right _ _)

theorem normalized_three_point {α : Type*} (u v : α → α → ℝ) (t : ℝ)
    (hu : ThreePoint u) (hv : ThreePoint v) :
    ThreePoint (fun i j => normalizedCoord (u i j) (v i j) t) := by
  intro i j k hij hik hjk
  have h := max_three_point (u i j) (u i k) (u j k) (v i j) (v i k) (v j k) t
    (hu i j k hij hik hjk) (hv i j k hij hik hjk)
  simpa only [normalizedCoord, max_sub_sub_right] using sub_le_sub_right h (max 0 t)

theorem ratio_hasDerivAt (a b c d e t : ℝ) (hQ : c * t ^ 2 + 2 * d * t + e ≠ 0) :
    HasDerivAt (ratio a b c d e)
      (2 * (a * t + b) * ((a * d - b * c) * t + (a * e - b * d)) /
        (c * t ^ 2 + 2 * d * t + e) ^ 2) t := by
  have hp : HasDerivAt (fun x : ℝ => a * x + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hq : HasDerivAt (fun x : ℝ => c * x ^ 2 + 2 * d * x + e)
      (2 * c * t + 2 * d) t := by
    convert ((((hasDerivAt_id t).pow 2).const_mul c).add
      ((hasDerivAt_id t).const_mul (2 * d))).add_const e using 1
    · funext x
      simp [Pi.pow_apply, Pi.add_apply, id]
      <;> ring
    · simp [id]
      <;> ring
  unfold ratio
  convert (hp.pow 2).div hq hQ using 1 <;> simp [Pi.pow_apply] <;> ring

theorem piece_optimum (a b c d e l r : ℝ) (hlr : l ≤ r)
    (hp : ∀ t ∈ Icc l r, 0 < a * t + b)
    (hq : ∀ t ∈ Icc l r, 0 < c * t ^ 2 + 2 * d * t + e) :
    ∃ t ∈ Icc l r, candidate a b c d e l r t ∧
      ∀ s ∈ Icc l r, ratio a b c d e s ≤ ratio a b c d e t := by
  have hder := fun t ht => ratio_hasDerivAt a b c d e t (ne_of_gt (hq t ht))
  have hc : ContinuousOn (ratio a b c d e) (Icc l r) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨l, le_rfl, hlr⟩ hc
  by_cases htl : t = l
  · exact ⟨t, ht, Or.inl htl, hmax⟩
  by_cases htr : t = r
  · exact ⟨t, ht, Or.inr (Or.inl htr), hmax⟩
  have hlt : l < t := lt_of_le_of_ne ht.1 (Ne.symm htl)
  have hrt : t < r := lt_of_le_of_ne ht.2 htr
  have hz := (hmax.isLocalMax (Icc_mem_nhds hlt hrt)).hasDerivAt_eq_zero (hder t ht)
  have hden : (c * t ^ 2 + 2 * d * t + e) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (hq t ht))
  have hnum : 2 * (a * t + b) * ((a * d - b * c) * t + (a * e - b * d)) = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hden
  have hlin : (a * d - b * c) * t + (a * e - b * d) = 0 :=
    (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (by norm_num) (ne_of_gt (hp t ht)))
  by_cases hk : a * d - b * c = 0
  · have he : a * e - b * d = 0 := by simpa [hk] using hlin
    have hconstant : ∀ s ∈ Icc l r, ratio a b c d e s = ratio a b c d e l := by
      apply constant_of_has_deriv_right_zero hc
      intro s hs
      have hs' : s ∈ Icc l r := ⟨hs.1, hs.2.le⟩
      have hd := hder s hs'
      simp only [hk, he, zero_mul, zero_add, mul_zero, zero_div] at hd
      exact hd.hasDerivWithinAt
    exact ⟨l, ⟨le_rfl, hlr⟩, Or.inl rfl, fun s hs => (hconstant s hs).le⟩
  · refine ⟨t, ht, Or.inr (Or.inr ⟨hk, ?_⟩), hmax⟩
    apply (eq_div_iff hk).2
    nlinarith [hlin]

theorem finite_piece_optimum {κ : Type*} [Fintype κ] [Nonempty κ]
    (a b c d e l r : κ → ℝ)
    (hlr : ∀ j, l j ≤ r j)
    (hp : ∀ j t, t ∈ Icc (l j) (r j) → 0 < a j * t + b j)
    (hq : ∀ j t, t ∈ Icc (l j) (r j) → 0 < c j * t ^ 2 + 2 * d j * t + e j) :
    ∃ j t, t ∈ Icc (l j) (r j) ∧ candidate (a j) (b j) (c j) (d j) (e j) (l j) (r j) t ∧
      ∀ k s, s ∈ Icc (l k) (r k) →
        ratio (a k) (b k) (c k) (d k) (e k) s ≤ ratio (a j) (b j) (c j) (d j) (e j) t := by
  classical
  choose x hx hc hm using fun j => piece_optimum (a j) (b j) (c j) (d j) (e j)
    (l j) (r j) (hlr j) (hp j) (hq j)
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image
    (fun j => ratio (a j) (b j) (c j) (d j) (e j) (x j)) Finset.univ_nonempty
  exact ⟨j, x j, hx j, hc j, fun k s hs => (hm k s hs).trans (hj k (Finset.mem_univ k))⟩

theorem quadratic_chord (A B C l r t : ℝ) :
    (r - l) * quadratic A B C t =
      (r - t) * quadratic A B C l + (t - l) * quadratic A B C r -
        A * (t - l) * (r - t) * (r - l) := by
  unfold quadratic
  ring

theorem quadratic_nonneg_concave (A B C l r t : ℝ) (hA : A ≤ 0)
    (hlr : l < r) (ht : t ∈ Icc l r)
    (hl : 0 ≤ quadratic A B C l) (hr : 0 ≤ quadratic A B C r) :
    0 ≤ quadratic A B C t := by
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2) hl
  have h2 := mul_nonneg (sub_nonneg.mpr ht.1) hr
  have h3 := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hA)
    (sub_nonneg.mpr ht.1)) (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr hlr.le)
  have hid := quadratic_chord A B C l r t
  have hprod : 0 ≤ (r - l) * quadratic A B C t := by nlinarith
  exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr hlr)).1 hprod

theorem quadratic_vertex_identity (A B C t : ℝ) (hA : A ≠ 0) :
    quadratic A B C t = A * (t - (-B / (2 * A))) ^ 2 +
      quadratic A B C (-B / (2 * A)) := by
  unfold quadratic
  field_simp [hA]
  <;> ring

theorem quadratic_nonneg_vertex (A B C t : ℝ) (hA : 0 < A)
    (hv : 0 ≤ quadratic A B C (-B / (2 * A))) :
    0 ≤ quadratic A B C t := by
  rw [quadratic_vertex_identity A B C t (ne_of_gt hA)]
  exact add_nonneg (mul_nonneg hA.le (sq_nonneg _)) hv

theorem quadratic_nonneg_left (A B C l t : ℝ) (hA : 0 < A)
    (hvertex : -B / (2 * A) ≤ l) (ht : l ≤ t)
    (hl : 0 ≤ quadratic A B C l) : 0 ≤ quadratic A B C t := by
  have hv : 0 ≤ 2 * A * l + B := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * A)).1 hvertex
    linarith
  have hprod := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ A * (t + l) + B by nlinarith)
  unfold quadratic at *
  nlinarith

theorem quadratic_nonneg_right (A B C r t : ℝ) (hA : 0 < A)
    (hvertex : r ≤ -B / (2 * A)) (ht : t ≤ r)
    (hr : 0 ≤ quadratic A B C r) : 0 ≤ quadratic A B C t := by
  have hv : 2 * A * r + B ≤ 0 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * A)).1 hvertex
    linarith
  have hprod := mul_nonneg (show 0 ≤ r - t by linarith)
    (show 0 ≤ -(A * (t + r) + B) by nlinarith)
  unfold quadratic at *
  nlinarith

theorem ratio_certificate (a b c d e K t : ℝ)
    (hQ : 0 < c * t ^ 2 + 2 * d * t + e)
    (hpoly : 0 ≤ quadratic (K * c - a ^ 2) (2 * K * d - 2 * a * b)
      (K * e - b ^ 2) t) : ratio a b c d e t ≤ K := by
  unfold ratio
  apply (div_le_iff₀ hQ).2
  unfold quadratic at hpoly
  nlinarith

theorem certificate_global {κ : Type*} (C K best : ℝ)
    (objective : ℝ → ℝ) (domain : Set ℝ) (piece : κ → Set ℝ)
    (a b c d e : κ → ℝ)
    (hcover : ∀ t ∈ domain, ∃ j, t ∈ piece j)
    (hformula : ∀ j t, t ∈ piece j → objective t = C - ratio (a j) (b j) (c j) (d j) (e j) t)
    (hbound : ∀ j t, t ∈ piece j → ratio (a j) (b j) (c j) (d j) (e j) t ≤ K)
    (hattained : best ∈ domain ∧ objective best = C - K) :
    best ∈ domain ∧ ∀ t ∈ domain, objective best ≤ objective t := by
  refine ⟨hattained.1, ?_⟩
  intro t ht
  obtain ⟨j, hj⟩ := hcover t ht
  rw [hattained.2, hformula j t hj]
  linarith [hbound j t hj]

end TropicalLineSearch
