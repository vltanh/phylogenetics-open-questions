module

public import CFNCertificate.Localization

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open Set Filter

namespace CFNCertificate

local instance (p : Prop) : Decidable p := Classical.propDecidable p

private def entropyCorrected (x : ℝ) : ℝ := -Real.binEntropy x - 2 * x^2

private theorem entropyCorrected_deriv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt entropyCorrected (Real.log x - Real.log (1 - x) - 4 * x) x := by
  have h := (Real.hasDerivAt_binEntropy hx.1.ne' hx.2.ne).neg.sub
    (((hasDerivAt_id x).pow 2).const_mul 2)
  convert h using 1
  · ext y
    simp [entropyCorrected]
  · simp
    ring

private theorem entropyCorrected_deriv2 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv entropyCorrected) (1 / x + 1 / (1 - x) - 4) x := by
  have hn : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1 := (Real.hasDerivAt_log hx.1.ne').sub
    ((Real.hasDerivAt_log hn).comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)))
  have h2 := h1.sub ((hasDerivAt_id x).const_mul 4)
  have h3 := h2.congr_of_eventuallyEq (f₁ := deriv entropyCorrected) (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (entropyCorrected_deriv y hy).deriv)
  convert h3 using 1
  simp

private theorem entropyCorrected_convex : ConvexOn ℝ (Icc 0 1) entropyCorrected := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact ((Real.binEntropy_continuous.neg).sub
      ((continuous_id.pow 2).const_mul 2)).continuousOn
  · rw [interior_Icc]
    exact fun x hx => (entropyCorrected_deriv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx => (entropyCorrected_deriv2 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    change 0 ≤ deriv (deriv entropyCorrected) x
    rw [(entropyCorrected_deriv2 x hx).deriv]
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have ht : 0 < x * (1 - x) := mul_pos hx0 hx1
    have he : 1 / x + 1 / (1 - x) = 1 / (x * (1 - x)) := by
      field_simp [hx0.ne', hx1.ne']
      ring
    rw [he, sub_nonneg, le_div_iff₀ ht]
    nlinarith [sq_nonneg (2 * x - 1)]

private theorem binary_pinsker (p q : ℝ) (hp : p ∈ Icc 0 1) (hq : q ∈ Ioo 0 1) :
    2 * (p - q)^2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  let slopeAt := Real.log q - Real.log (1 - q) - 4 * q
  have hderiv : HasDerivAt entropyCorrected slopeAt q := entropyCorrected_deriv q hq
  have hq' : q ∈ Icc 0 1 := ⟨hq.1.le, hq.2.le⟩
  have tangent : entropyCorrected q + slopeAt * (p - q) ≤ entropyCorrected p := by
    rcases lt_trichotomy p q with h | rfl | h
    · have hs := entropyCorrected_convex.slope_le_of_hasDerivAt hp hq' h hderiv
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
      linarith
    · simp
    · have hs := entropyCorrected_convex.le_slope_of_hasDerivAt hq' hp h hderiv
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
      linarith
  have logTerm (x y : ℝ) (hy : 0 < y) :
      x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_div hx hy.ne', mul_sub]
  rw [logTerm p q hq.1, logTerm (1 - p) (1 - q) (sub_pos.mpr hq.2)]
  simp only [entropyCorrected, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, slopeAt] at tangent
  nlinarith only [tangent]

private theorem sum_log_partition {A : Type} (B : Finset A) (p q : A → ℝ)
    (hp : ∀ a ∈ B, 0 ≤ p a) (hq : ∀ a ∈ B, 0 ≤ q a)
    (support : ∀ a ∈ B, 0 < p a → 0 < q a) :
    (∑ a ∈ B, p a) * Real.log ((∑ a ∈ B, p a) / (∑ a ∈ B, q a)) ≤
      ∑ a ∈ B, p a * Real.log (p a / q a) := by
  let P := ∑ a ∈ B, p a
  let Q := ∑ a ∈ B, q a
  have hQ : 0 ≤ Q := Finset.sum_nonneg hq
  have hpz (a : A) (ha : a ∈ B) (hza : q a = 0) : p a = 0 :=
    le_antisymm (le_of_not_gt fun h => (support a ha h).ne' hza) (hp a ha)
  by_cases hQz : Q = 0
  · have hz (a : A) (ha : a ∈ B) : p a = 0 :=
      hpz a ha ((Finset.sum_eq_zero_iff_of_nonneg hq).mp hQz a ha)
    have hzero : (∑ a ∈ B, p a * Real.log (p a / q a)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [hz a ha]
    simp [show (∑ a ∈ B, q a) = 0 from hQz, hzero]
  · have hQp := lt_of_le_of_ne hQ (Ne.symm hQz)
    have hw : (∑ a ∈ B, q a / Q) = 1 := by
      rw [← Finset.sum_div, show (∑ a ∈ B, q a) = Q from rfl, div_self hQz]
    have hmean : (∑ a ∈ B, (q a / Q) • (p a / q a)) = P / Q := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a ha
      rw [smul_eq_mul]
      by_cases hz : q a = 0
      · simp [hz, hpz a ha hz]
      · field_simp
    have jensen := Real.convexOn_mul_log.map_sum_le
      (t := B) (w := fun a => q a / Q) (p := fun a => p a / q a)
      (fun a ha => div_nonneg (hq a ha) hQ) hw (fun a ha => div_nonneg (hp a ha) (hq a ha))
    rw [hmean] at jensen
    change P * Real.log (P / Q) ≤ _
    have h := mul_le_mul_of_nonneg_left jensen hQ
    rw [Finset.mul_sum] at h
    have hleft : Q * (P / Q * Real.log (P / Q)) = P * Real.log (P / Q) := by
      field_simp
    rw [hleft] at h
    refine h.trans_eq (Finset.sum_congr rfl ?_)
    intro a ha
    rw [smul_eq_mul]
    by_cases hz : q a = 0
    · simp [hz, hpz a ha hz]
    · field_simp

private theorem finite_pinsker {A : Type} (S : Finset A) (p q : A → ℝ)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a)
    (hpone : ∑ a ∈ S, p a = 1) (hqone : ∑ a ∈ S, q a = 1)
    (support : ∀ a ∈ S, 0 < p a → 0 < q a) :
    (∑ a ∈ S, |p a - q a|)^2 ≤ 2 * (∑ a ∈ S, p a * Real.log (p a / q a)) := by
  let large := S.filter fun a => q a ≤ p a
  let small := S.filter fun a => ¬ q a ≤ p a
  let x := ∑ a ∈ large, p a
  let y := ∑ a ∈ large, q a
  have hlarge : large ⊆ S := Finset.filter_subset _ _
  have hsmall : small ⊆ S := Finset.filter_subset _ _
  have px : 0 ≤ x := Finset.sum_nonneg fun a ha => hp a (hlarge ha)
  have qy : 0 ≤ y := Finset.sum_nonneg fun a ha => hq a (hlarge ha)
  have ps : (∑ a ∈ small, p a) = 1 - x := by
    have he := Finset.sum_filter_add_sum_filter_not S (fun a => q a ≤ p a) (f := p)
    change x + (∑ a ∈ small, p a) = ∑ a ∈ S, p a at he
    linarith
  have qs : (∑ a ∈ small, q a) = 1 - y := by
    have he := Finset.sum_filter_add_sum_filter_not S (fun a => q a ≤ p a) (f := q)
    change y + (∑ a ∈ small, q a) = ∑ a ∈ S, q a at he
    linarith
  have xupper : x ≤ 1 := by
    have h := Finset.sum_nonneg (s := small) (fun a ha => hp a (hsmall ha))
    linarith
  have yupper : y ≤ 1 := by
    have h := Finset.sum_nonneg (s := small) (fun a ha => hq a (hsmall ha))
    linarith
  have hd : (∑ a ∈ S, |p a - q a|) = 2 * (x - y) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun a => q a ≤ p a)]
    change (∑ a ∈ large, |p a - q a|) + (∑ a ∈ small, |p a - q a|) = _
    have hlarge' : (∑ a ∈ large, |p a - q a|) = x - y := by
      unfold x y
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      exact fun a ha => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)
    have hsmall' : (∑ a ∈ small, |p a - q a|) = (1 - y) - (1 - x) := by
      rw [← qs, ← ps, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      exact (abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2)))).trans
        (neg_sub _ _)
    rw [hlarge', hsmall']
    ring
  have hj (B : Finset A) (hB : B ⊆ S) :=
    sum_log_partition B p q (fun a ha => hp a (hB ha)) (fun a ha => hq a (hB ha))
      (fun a ha => support a (hB ha))
  have he := add_le_add (hj large hlarge) (hj small hsmall)
  change x * Real.log (x / y) +
    (∑ a ∈ small, p a) * Real.log ((∑ a ∈ small, p a) / (∑ a ∈ small, q a)) ≤ _ at he
  rw [ps, qs] at he
  have hright := Finset.sum_filter_add_sum_filter_not S (fun a => q a ≤ p a)
    (f := fun a => p a * Real.log (p a / q a))
  change ((∑ a ∈ large, p a * Real.log (p a / q a)) +
    ∑ a ∈ small, p a * Real.log (p a / q a)) = _ at hright
  rw [hright] at he
  have hz (B : Finset A) (hB : B ⊆ S) (hzero : (∑ a ∈ B, q a) = 0) :
      (∑ a ∈ B, p a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun a ha => hq a (hB ha))).mp hzero a ha
    exact le_antisymm (le_of_not_gt (fun hh' => (support a (hB ha) hh').ne' hh)) (hp a (hB ha))
  have hpin : 2 * (x - y)^2 ≤
      x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y)) := by
    rcases qy.eq_or_lt with hzero | hpos
    · have hx0 : x = 0 := hz large hlarge hzero.symm
      simp [← hzero, hx0]
    · rcases yupper.eq_or_lt with hone | hlt
      · have hs0 := hz small hsmall (by rw [qs, hone, sub_self])
        have hx1 : x = 1 := by linarith
        simp [hone, hx1]
      · exact binary_pinsker x y ⟨px, xupper⟩ ⟨hpos, hlt⟩
  rw [hd]
  nlinarith only [hpin, he]

theorem competitor_distance {n : Nat} (r q p : Pattern n → ℝ)
    (data : DataLaw r) (reference : DataLaw q) (model : DataLaw p)
    (positive : ∀ x ∈ folded n, 0 < q x) (competitive : Competitive r q p)
    (s : ℝ) (slack : 0 < s ∧ 8 * chiSquared r q < s ^ 2) :
    diffNorm p q < s := by
  have pinsker (z : Pattern n → ℝ) (hz : DataLaw z) (hs : PositiveOn r z) :
      diffNorm r z ^ 2 ≤ 2 * entropyLoss r z := by
    have hf : (∑ x ∈ (folded n).filter fun x => 0 < r x, r x * Real.log (r x / z x)) =
        ∑ x ∈ folded n, r x * Real.log (r x / z x) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hx'
      have hzero : r x = 0 := le_antisymm
        (le_of_not_gt fun hp => hx' (Finset.mem_filter.mpr ⟨hx, hp⟩)) (data.1 x hx)
      simp [hzero]
    unfold diffNorm entropyLoss
    rw [hf]
    exact finite_pinsker (folded n) r z data.1 hz.1 data.2 hz.2 hs
  exact competitor_distance_of_pinsker r q p data positive competitive
    (pinsker p model competitive.1) (pinsker q reference (fun x hx _ => positive x hx))
    s slack

end CFNCertificate
