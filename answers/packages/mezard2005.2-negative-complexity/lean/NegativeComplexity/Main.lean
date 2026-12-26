module

public import NegativeComplexity.Defs

@[expose] public section

set_option autoImplicit false

namespace NegativeComplexity

open scoped BigOperators

private theorem raw_edge_formula (lambda a b : ℝ) :
    rawEdge lambda a b = edgeWeight lambda a b / 2 := by
  simp [rawEdge, channel, posterior, spin, edgeWeight]
  ring

private theorem raw_vertex_formula {d : ℕ} (lambda : ℝ) (m : Fin d → ℝ) :
    rawVertex lambda m = vertexWeight lambda m / 2^d * 2 := by
  have hinner (x : Bool) (i : Fin d) :
      (∑ y : Bool, channel lambda x y * posterior (m i) y) =
        (1 + lambda * spin x * m i) / 2 := by
    cases x <;> simp [channel, posterior, spin] <;> ring
  simp only [rawVertex, hinner]
  simp [spin, Finset.prod_div_distrib, vertexWeight, sub_eq_add_neg]
  ring

theorem binary_normalizations {d : ℕ} (lambda a b : ℝ) (m : Fin d → ℝ) :
    rawEdge lambda a b / rawEdge lambda 0 0 = edgeWeight lambda a b ∧
      rawVertex lambda m / rawVertex lambda (fun _ : Fin d => 0) = vertexWeight lambda m := by
  constructor
  · rw [raw_edge_formula, raw_edge_formula]
    norm_num [edgeWeight]
    ring
  · rw [raw_vertex_formula, raw_vertex_formula]
    have hz : vertexWeight lambda (fun _ : Fin d => 0) = 1 := by simp [vertexWeight]
    rw [hz]
    have hd : (2 : ℝ)^d ≠ 0 := pow_ne_zero d (by norm_num)
    field_simp

private lemma log_series_sharp_nonnegative {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (N : ℕ) :
    (1/2 : ℝ) * Real.log ((1+z)/(1-z)) -
      (∑ i ∈ Finset.range N, z^(2*i+1)/(2*(i : ℝ)+1)) ≤
      z^(2*N+1)/((2*(N : ℝ)+1)*(1-z^2)) := by
  let F (x : ℝ) := (1/2 : ℝ) * Real.log ((1+x)/(1-x)) -
    ∑ i ∈ Finset.range N, x^(2*i+1)/(2*(i : ℝ)+1)
  let G (x : ℝ) := x^(2*N+1)/((2*(N : ℝ)+1)*(1-z^2)) - F x
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) z) :
      HasDerivAt G (x^(2*N)/(1-z^2) - x^(2*N)/(1-x^2)) x := by
    have hF := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range N
      (by linarith [hx.1] : -1 < x) (hx.2.trans_lt hz1)
    have hF' : HasDerivAt F (x^(2*N)/(1-x^2)) x := by
      simpa only [F, ← pow_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_succ, Nat.cast_one,
        Nat.cast_ofNat] using hF
    have hG := ((hasDerivAt_pow (2*N+1) x).div_const
      ((2*(N : ℝ)+1)*(1-z^2))).sub hF'
    convert hG using 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel]
    have hN : 0 < (2*(N : ℝ)+1) := by positivity
    have hZ : 0 < 1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz1) (by linarith : 0 < 1+z)]
    field_simp
  have hmon : MonotoneOn G (Set.Icc (0 : ℝ) z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_left (pow_nonneg hx.1.le _)
      · nlinarith [mul_pos (sub_pos.mpr hz1) (by linarith : 0 < 1+z)]
      · have hh := pow_le_pow_left₀ hx.1.le hx.2.le 2
        linarith
  have h := hmon ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  have hg : G 0 = 0 := by simp [G, F]
  rw [hg] at h
  exact sub_nonneg.mp h

private lemma log_remainder_absolute {z : ℝ} (hz : |z| < 1) (N : ℕ) :
    |(1/2 : ℝ) * Real.log ((1+z)/(1-z)) -
      (∑ i ∈ Finset.range N, z^(2*i+1)/(2*(i : ℝ)+1))| ≤
      |z|^(2*N+1)/((2*(N : ℝ)+1)*(1-z^2)) := by
  have hpositive (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
      |(1/2 : ℝ) * Real.log ((1+x)/(1-x)) -
        (∑ i ∈ Finset.range N, x^(2*i+1)/(2*(i : ℝ)+1))| ≤
        x^(2*N+1)/((2*(N : ℝ)+1)*(1-x^2)) := by
    have hl := Real.sum_range_le_log_div hx0 hx1 N
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact log_series_sharp_nonnegative hx0 hx1 N
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h] at hz ⊢
    exact hpositive z h hz
  · have hm : 0 ≤ -z := neg_nonneg.mpr h.le
    rw [abs_of_neg h] at hz ⊢
    have heven : (-z)^2 = z^2 := by ring
    have hs (i : ℕ) : (-z)^(2*i+1) = -(z^(2*i+1)) := by
      rw [pow_succ, pow_mul (-z) 2 i, neg_sq, ← pow_mul, pow_succ]
      ring
    have hlog : Real.log ((1+(-z))/(1-(-z))) = -Real.log ((1+z)/(1-z)) := by
      rw [← Real.log_inv]
      congr 1
      simp only [sub_eq_add_neg, neg_neg, inv_div]
    have hh := hpositive (-z) hm hz
    simp only [heven, hlog, hs, neg_div, Finset.sum_neg_distrib] at hh
    rw [show (1/2 : ℝ)*(-Real.log ((1+z)/(1-z))) -
      -(∑ i ∈ Finset.range N, z^(2*i+1)/(2*(i : ℝ)+1)) =
      -((1/2 : ℝ)*Real.log ((1+z)/(1-z)) -
        ∑ i ∈ Finset.range N, z^(2*i+1)/(2*(i : ℝ)+1)) by ring, abs_neg] at hh
    simpa only [hs, neg_div] using hh

theorem log_interval (w : ℝ) (N : ℕ) (h : 0 < w) :
    let z := (w - 1) / (w + 1)
    |Real.log w - 2 * (∑ i ∈ Finset.range N, z^(2*i+1) / (2*(i : ℝ)+1))| ≤
      2 * |z|^(2*N+1) / ((2*(N : ℝ)+1) * (1-z^2)) := by
  let z := (w - 1) / (w + 1)
  have hw : 0 < w+1 := by linarith
  have hz : |z| < 1 := abs_lt.mpr
    ⟨(lt_div_iff₀ hw).mpr (by linarith), (div_lt_iff₀ hw).mpr (by linarith)⟩
  have heq : (1+z)/(1-z) = w := by
    have hzd : 1-z ≠ 0 := by linarith [(abs_lt.mp hz).2]
    apply (div_eq_iff hzd).mpr
    dsimp [z]
    field_simp [hw.ne']
    ring
  have hh := log_remainder_absolute hz N
  rw [heq] at hh
  change |Real.log w - 2 * (∑ i ∈ Finset.range N, z^(2*i+1)/(2*(i : ℝ)+1))| ≤ _
  rw [show Real.log w - 2 * (∑ i ∈ Finset.range N, z^(2*i+1)/(2*(i : ℝ)+1)) =
    2 * ((1/2 : ℝ) * Real.log w - ∑ i ∈ Finset.range N, z^(2*i+1)/(2*(i : ℝ)+1)) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

private theorem push_weights {A : Type} [Fintype A] (w m : A → ℝ) (S : Finset ℝ)
    (hs : ∀ a, m a ∈ S) (f : ℝ → ℝ) :
    (∑ a, w a * f (m a)) = ∑ z ∈ S, (∑ a, if m a = z then w a else 0) * f z := by
  classical
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [Finset.sum_ite_eq, hs a]

theorem color_invariant_complexity {A : Type} [Fintype A] (k : ℕ) (lambda : ℝ)
    (w m : A → ℝ) (hs : colorInvariant w m) :
    complexity k lambda w m = complexity k (-lambda) w m := by
  classical
  let S := Finset.univ.image m ∪ Finset.univ.image (fun a => -m a)
  have hin (a : A) : m a ∈ S := by exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have hin' (a : A) : -m a ∈ S := by exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp))
  have hpush (f : ℝ → ℝ) : (∑ a, w a * f (m a)) = ∑ a, w a * f (-m a) := by
    rw [push_weights w m S hin f, push_weights w (fun a => -m a) S hin' f]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    convert hs z using 2
    simp_rw [neg_eq_iff_eq_neg]
  have hvertex (χ : Fin (k+1) → A) :
      vertexWeight lambda (fun i => m (χ i)) = vertexWeight (-lambda) (fun i => m (χ i)) := by
    simp [vertexWeight, neg_mul, sub_eq_add_neg, add_comm]
  have hedge (a : A) :
      (∑ b, w a * w b * weightedLog (edgeWeight lambda (m a) (m b))) =
        ∑ b, w a * w b * weightedLog (edgeWeight (-lambda) (m a) (m b)) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hh := hpush (fun z => weightedLog (edgeWeight lambda (m a) z))
    simp [edgeWeight, mul_neg, neg_mul] at hh ⊢
    simpa [mul_assoc] using hh
  simp only [complexity, hvertex, hedge]

end NegativeComplexity
