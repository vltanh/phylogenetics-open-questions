import Mathlib

/-! Coordinates (j,0) for different rays represent the same spider origin.
No quotient is needed: spiderDist is zero between all such representations.
All new mathematical claims are stated for these explicit coordinates. -/
namespace UncertaintyPoolingChallenge

noncomputable section

def total {R : Type*} [Fintype R] (m : R → ℝ) : ℝ := ∑ j, m j

def folded {R : Type*} [Fintype R] (m : R → ℝ) (j : R) : ℝ :=
  2 * m j - total m

/-- Exactly realizable radial moment data; the zero condition must not be omitted. -/
structure Moments (R : Type*) [Fintype R] where
  first : R → ℝ
  second : ℝ
  nonneg : ∀ j, 0 ≤ first j
  sq_le : (total first) ^ 2 ≤ second
  zero_second : total first = 0 → second = 0

def ScoreValid {R : Type*} (f : R → ℝ) : Prop :=
  ∀ j k, j ≠ k → f j + f k ≤ 0

def MeanScore {R : Type*} (f : R → ℝ) (j : R) (r : ℝ) : Prop :=
  0 ≤ r ∧ (r = 0 → ∀ k, f k ≤ 0) ∧ (0 < r → f j = r)

def risk {R : Type*} [Fintype R] (m : Moments R) (j : R) (r : ℝ) : ℝ :=
  m.second + r ^ 2 - 2 * r * folded m.first j

def MeanAt {R : Type*} [Fintype R] (m : Moments R) (j : R) (r : ℝ) : Prop :=
  MeanScore (folded m.first) j r

structure Study (R : Type*) where
  ray : R
  radius : ℝ
  variance : ℝ
  radius_nonneg : 0 ≤ radius
  variance_nonneg : 0 ≤ variance

def Compatible {R : Type*} [Fintype R] (s : Study R) (m : Moments R) : Prop :=
  MeanAt m s.ray s.radius ∧ m.second = s.radius ^ 2 + s.variance

def upperScore {R : Type*} [DecidableEq R] (s : Study R) (j : R) : ℝ :=
  if 0 < s.radius ∧ s.ray = j then s.radius else -s.radius

def lowerScore {R : Type*} [DecidableEq R] (s : Study R) (j : R) : ℝ :=
  if 0 < s.radius ∧ s.ray = j then s.radius else -Real.sqrt (s.radius ^ 2 + s.variance)

def poolScore {I R : Type*} [Fintype I] [Fintype R]
    (w : I → ℝ) (m : I → Moments R) (j : R) : ℝ :=
  ∑ i, w i * folded (m i).first j

def pooledRisk {I R : Type*} [Fintype I] [Fintype R]
    (w : I → ℝ) (m : I → Moments R) (j : R) (r : ℝ) : ℝ :=
  ∑ i, w i * risk (m i) j r

def upperPool {I R : Type*} [Fintype I] [DecidableEq R]
    (w : I → ℝ) (s : I → Study R) (j : R) : ℝ := ∑ i, w i * upperScore (s i) j

def lowerPool {I R : Type*} [Fintype I] [DecidableEq R]
    (w : I → ℝ) (s : I → Study R) (j : R) : ℝ := ∑ i, w i * lowerScore (s i) j

def spiderDist {R : Type*} [DecidableEq R] (j : R) (r : ℝ) (k : R) (s : ℝ) : ℝ :=
  if j = k then |r - s| else r + s

def squaredDistance {R : Type*} [DecidableEq R]
    (j : R) (r : ℝ) (k : R) (s : ℝ) : ℝ :=
  if j = k then (r - s) ^ 2 else (r + s) ^ 2

/-- An arbitrary finite probability law, including zero-radius atoms. -/
structure AtomicLaw (A R : Type*) [Fintype A] where
  weight : A → ℝ
  ray : A → R
  radius : A → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  radius_nonneg : ∀ a, 0 ≤ radius a
  weight_sum : ∑ a, weight a = 1

def atomicFirst {A R : Type*} [Fintype A] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) : ℝ :=
  ∑ a, p.weight a * if p.ray a = j then p.radius a else 0

def atomicSecond {A R : Type*} [Fintype A] (p : AtomicLaw A R) : ℝ :=
  ∑ a, p.weight a * (p.radius a) ^ 2

def atomicRisk {A R : Type*} [Fintype A] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) (r : ℝ) : ℝ :=
  ∑ a, p.weight a * squaredDistance j r (p.ray a) (p.radius a)

def AtomicSummary {A R : Type*} [Fintype A] [DecidableEq R]
    (s : Study R) (p : AtomicLaw A R) : Prop :=
  (∀ k t, 0 ≤ t → atomicRisk p s.ray s.radius ≤ atomicRisk p k t) ∧
    atomicRisk p s.ray s.radius = s.variance

def atomicPooledRisk {I A R : Type*} [Fintype I] [Fintype A] [DecidableEq R]
    (w : I → ℝ) (p : I → AtomicLaw A R) (j : R) (r : ℝ) : ℝ :=
  ∑ i, w i * atomicRisk (p i) j r

def AtomicPoolMean {I A R : Type*} [Fintype I] [Fintype A] [DecidableEq R]
    (w : I → ℝ) (p : I → AtomicLaw A R) (j : R) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ k t, 0 ≤ t → atomicPooledRisk w p j r ≤ atomicPooledRisk w p k t

def UniversallyPoolEquivalent {R : Type*} [Fintype R] (m n : Moments R) : Prop :=
  ∀ z : Moments R, ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ j r,
    MeanScore (fun k => w * folded m.first k + (1 - w) * folded z.first k) j r ↔
      MeanScore (fun k => w * folded n.first k + (1 - w) * folded z.first k) j r

def twoFirst {R : Type*} [DecidableEq R] (a b : R) (x y : ℝ) : R → ℝ :=
  fun j => (if j = a then x else 0) + (if j = b then y else 0)

def TwoSupported {R : Type*} [Fintype R] [DecidableEq R] (m : Moments R) : Prop :=
  ∃ a b : R, ∃ x y : ℝ, m.first = twoFirst a b x y

def ThreeAtomic {R : Type*} [Fintype R] (p : AtomicLaw (Option R) R) : Prop :=
  ∃ a b : R, ∀ k, k ≠ a → k ≠ b → p.weight (some k) = 0

end

end UncertaintyPoolingChallenge

namespace UncertaintyPoolingChallenge

noncomputable section

theorem total_nonneg {R : Type*} [Fintype R] {m : R → ℝ}
    (hm : ∀ j, 0 ≤ m j) : 0 ≤ total m := Finset.sum_nonneg (fun j _ => hm j)

theorem first_le_total {R : Type*} [Fintype R] (m : Moments R) (j : R) :
    m.first j ≤ total m.first :=
  Finset.single_le_sum (fun k _ => m.nonneg k) (Finset.mem_univ j)

theorem two_first_le_total {R : Type*} [Fintype R] [DecidableEq R]
    (m : Moments R) {j k : R} (hjk : j ≠ k) :
    m.first j + m.first k ≤ total m.first := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({j, k} : Finset R) ⊆ Finset.univ by intro a ha; exact Finset.mem_univ a)
    (fun a _ _ => m.nonneg a)
  simpa [total, hjk] using h

theorem folded_valid {R : Type*} [Fintype R] [DecidableEq R]
    (m : Moments R) : ScoreValid (folded m.first) := by
  intro j k hjk
  have h := two_first_le_total m hjk
  unfold folded
  linarith

theorem second_nonneg {R : Type*} [Fintype R] (m : Moments R) : 0 ≤ m.second :=
  le_trans (sq_nonneg _) m.sq_le

theorem total_le_sqrt {R : Type*} [Fintype R] (m : Moments R) :
    total m.first ≤ Real.sqrt m.second := by
  have hq := Real.sq_sqrt (second_nonneg m)
  have hs := Real.sqrt_nonneg m.second
  have hm := total_nonneg m.nonneg
  nlinarith [m.sq_le]

theorem folded_lower {R : Type*} [Fintype R] (m : Moments R) (j : R) :
    -Real.sqrt m.second ≤ folded m.first j := by
  have h := total_le_sqrt m
  have hn := m.nonneg j
  unfold folded
  linarith

/-- The elementary quadratic criterion is proved, not assumed in the summary model. -/
theorem mean_score_minimizes {R : Type*} [DecidableEq R]
    {f : R → ℝ} (valid : ScoreValid f) {j : R} {r : ℝ}
    (hm : MeanScore f j r) (Q : ℝ) :
    ∀ k t, 0 ≤ t → Q + r ^ 2 - 2 * r * f j ≤ Q + t ^ 2 - 2 * t * f k := by
  intro k t ht
  by_cases hr : r = 0
  · have hf := hm.2.1 hr k
    have hp : 0 ≤ -2 * t * f k := by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hf]
    subst r
    nlinarith [sq_nonneg t]
  · have hrp : 0 < r := lt_of_le_of_ne hm.1 (Ne.symm hr)
    have hfr := hm.2.2 hrp
    by_cases hkj : k = j
    · subst k
      nlinarith [sq_nonneg (t - r)]
    · have hf := valid j k (Ne.symm hkj)
      have hfk : f k ≤ 0 := by linarith
      have hp := mul_nonpos_of_nonneg_of_nonpos ht hfk
      nlinarith [sq_nonneg t, sq_nonneg r]

/-- Positive optimal radii equal their folded score; an origin optimum has
all folded scores nonpositive. -/
theorem minimizes_mean_score {R : Type*} {f : R → ℝ} {j : R} {r Q : ℝ}
    (hr : 0 ≤ r)
    (hmin : ∀ k t, 0 ≤ t → Q + r ^ 2 - 2 * r * f j ≤ Q + t ^ 2 - 2 * t * f k) :
    MeanScore f j r := by
  refine ⟨hr, ?_, ?_⟩
  · intro hzero k
    by_contra h
    have hp : 0 < f k := by linarith
    have hh := hmin k (f k) (le_of_lt hp)
    subst r
    nlinarith [sq_pos_of_pos hp]
  · intro hp
    by_cases hf : 0 ≤ f j
    · have hh := hmin j (f j) hf
      have hz : (r - f j) ^ 2 = 0 := le_antisymm (by nlinarith [hh]) (sq_nonneg _)
      have heq : r = f j := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
      exact heq.symm
    · have hh := hmin j 0 (le_refl 0)
      have hfn : f j < 0 := lt_of_not_ge hf
      have hprod : r * f j < 0 := mul_neg_of_pos_of_neg hp hfn
      nlinarith [sq_pos_of_pos hp]

theorem mean_iff_risk_minimum {R : Type*} [Fintype R] [DecidableEq R]
    (m : Moments R) (j : R) (r : ℝ) (hr : 0 ≤ r) :
    MeanAt m j r ↔ ∀ k t, 0 ≤ t → risk m j r ≤ risk m k t := by
  constructor
  · intro hm
    exact mean_score_minimizes (folded_valid m) hm m.second
  · intro hm
    exact minimizes_mean_score hr hm

theorem summary_risk_value {R : Type*} [Fintype R]
    {s : Study R} {m : Moments R} (h : Compatible s m) :
    risk m s.ray s.radius = s.variance := by
  by_cases hr : s.radius = 0
  · simp [risk, h.2, hr]
  · have hp : 0 < s.radius := lt_of_le_of_ne s.radius_nonneg (Ne.symm hr)
    have hf := h.1.2.2 hp
    simp only [risk, h.2, hf]
    ring

theorem one_study_score_bounds {R : Type*} [Fintype R] [DecidableEq R]
    {s : Study R} {m : Moments R} (h : Compatible s m) (j : R) :
    lowerScore s j ≤ folded m.first j ∧ folded m.first j ≤ upperScore s j := by
  by_cases active : 0 < s.radius ∧ s.ray = j
  · rcases active with ⟨hr, rfl⟩
    have hf := h.1.2.2 hr
    simp [lowerScore, upperScore, hr, hf]
  · have low := folded_lower m j
    rw [h.2] at low
    have upper : folded m.first j ≤ -s.radius := by
      by_cases hr : s.radius = 0
      · simpa [hr] using h.1.2.1 hr j
      · have hp : 0 < s.radius := lt_of_le_of_ne s.radius_nonneg (Ne.symm hr)
        have hj : s.ray ≠ j := by intro heq; exact active ⟨hp, heq⟩
        have hf := h.1.2.2 hp
        have pair := folded_valid m s.ray j hj
        linarith
    exact ⟨by simpa [lowerScore, active] using low,
      by simpa [upperScore, active] using upper⟩

theorem pool_score_valid {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (m : I → Moments R) :
    ScoreValid (poolScore w m) := by
  intro j k hjk
  unfold poolScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i hi
  have h := mul_nonpos_of_nonneg_of_nonpos (hw i) (folded_valid (m i) j k hjk)
  nlinarith

theorem pooled_risk_formula {I R : Type*} [Fintype I] [Fintype R]
    {w : I → ℝ} (hw : ∑ i, w i = 1) (m : I → Moments R) (j : R) (r : ℝ) :
    pooledRisk w m j r = (∑ i, w i * (m i).second) + r ^ 2 - 2 * r * poolScore w m j := by
  unfold pooledRisk risk poolScore
  calc
    _ = ∑ i, (w i * (m i).second + w i * r ^ 2 -
        2 * r * (w i * folded (m i).first j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, w i * (m i).second) + (∑ i, w i) * r ^ 2 -
        2 * r * (∑ i, w i * folded (m i).first j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [hw]; ring

theorem pooled_score_bounds {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : I → Study R}
    {m : I → Moments R} (hc : ∀ i, Compatible (s i) (m i)) (j : R) :
    lowerPool w s j ≤ poolScore w m j ∧ poolScore w m j ≤ upperPool w s j := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (one_study_score_bounds (hc i) j).1 (hw i)
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (one_study_score_bounds (hc i) j).2 (hw i)

end

end UncertaintyPoolingChallenge

namespace UncertaintyPoolingChallenge

noncomputable section

theorem atomic_total {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) : total (atomicFirst p) = ∑ a, p.weight a * p.radius a := by
  unfold total atomicFirst
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp [mul_ite, eq_comm]

theorem atomic_first_nonneg {A R : Type*} [Fintype A] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) : 0 ≤ atomicFirst p j := by
  apply Finset.sum_nonneg
  intro a ha
  apply mul_nonneg (p.weight_nonneg a)
  split_ifs
  · exact p.radius_nonneg a
  · exact le_refl 0

theorem atomic_variance_identity {A R : Type*} [Fintype A]
    (p : AtomicLaw A R) :
    (∑ a, p.weight a * (p.radius a - ∑ b, p.weight b * p.radius b) ^ 2) =
      atomicSecond p - (∑ b, p.weight b * p.radius b) ^ 2 := by
  let M := ∑ b, p.weight b * p.radius b
  change (∑ a, p.weight a * (p.radius a - M) ^ 2) = atomicSecond p - M ^ 2
  calc
    _ = ∑ a, (p.weight a * (p.radius a) ^ 2 -
        2 * M * (p.weight a * p.radius a) + p.weight a * M ^ 2) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = atomicSecond p - 2 * M * M + (∑ a, p.weight a) * M ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    _ = _ := by rw [p.weight_sum]; ring

theorem atomic_moment_feasible {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) :
    (total (atomicFirst p)) ^ 2 ≤ atomicSecond p ∧
      (total (atomicFirst p) = 0 → atomicSecond p = 0) := by
  rw [atomic_total]
  constructor
  · have hn : 0 ≤ ∑ a, p.weight a * (p.radius a - ∑ b, p.weight b * p.radius b) ^ 2 :=
      Finset.sum_nonneg (fun a _ => mul_nonneg (p.weight_nonneg a) (sq_nonneg _))
    rw [atomic_variance_identity] at hn
    linarith
  · intro hz
    have hterm : ∀ a, p.weight a * p.radius a = 0 := by
      intro a
      have hle := Finset.single_le_sum
        (fun b _ => mul_nonneg (p.weight_nonneg b) (p.radius_nonneg b))
        (Finset.mem_univ a)
      have hnon := mul_nonneg (p.weight_nonneg a) (p.radius_nonneg a)
      linarith
    unfold atomicSecond
    apply Finset.sum_eq_zero
    intro a ha
    calc
      p.weight a * (p.radius a) ^ 2 = (p.weight a * p.radius a) * p.radius a := by ring
      _ = 0 := by rw [hterm]; ring

theorem atomic_risk_formula {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) (r : ℝ) :
    atomicRisk p j r = atomicSecond p + r ^ 2 - 2 * r * folded (atomicFirst p) j := by
  have each : ∀ a, p.weight a * squaredDistance j r (p.ray a) (p.radius a) =
      p.weight a * (p.radius a) ^ 2 + p.weight a * r ^ 2 -
        2 * r * (2 * (p.weight a * if p.ray a = j then p.radius a else 0) -
          p.weight a * p.radius a) := by
    intro a
    by_cases heq : p.ray a = j
    · subst j
      simp only [squaredDistance, ite_true]
      ring
    · have hne : j ≠ p.ray a := Ne.symm heq
      simp only [squaredDistance, ite_eq_right hne, ite_eq_right heq]
      ring
  unfold atomicRisk
  simp_rw [each]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, p.weight_sum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← atomic_total p]
  simp only [one_mul, folded, atomicFirst, atomicSecond]

/-- Every feasible moment record has an actual finite probability law using
at most one atom per ray plus the origin. -/
theorem realize_moments_with_support {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second ∧
      ∀ j, m.first j = 0 → p.weight (some j) = 0 := by
  let M := total m.first
  by_cases hzero : M = 0
  · have hm : ∀ j, m.first j = 0 := by
      intro j
      have h1 := first_le_total m j
      have h2 := m.nonneg j
      change M = 0 at hzero
      change m.first j ≤ M at h1
      linarith
    have hq : m.second = 0 := m.zero_second hzero
    let p : AtomicLaw (Option R) R := {
      weight := fun o => match o with | none => 1 | some _ => 0
      ray := fun o => o.getD anchor
      radius := fun _ => 0
      weight_nonneg := by intro o; cases o <;> norm_num
      radius_nonneg := by intro o; exact le_refl 0
      weight_sum := by simp [Fintype.sum_option] }
    refine ⟨p, ?_, ?_, ?_⟩
    · funext j
      simp [p, atomicFirst, hm]
    · simp [p, atomicSecond, hq]
    · intro j hj
      rfl
  · have hM : 0 < M := lt_of_le_of_ne (total_nonneg m.nonneg) (Ne.symm hzero)
    have hQ : 0 < m.second := by
      have hs := m.sq_le
      change M ^ 2 ≤ m.second at hs
      nlinarith [sq_pos_of_pos hM]
    have fraction : M ^ 2 / m.second ≤ 1 := by
      apply (div_le_iff₀ hQ).mpr
      simpa [M] using m.sq_le
    let p : AtomicLaw (Option R) R := {
      weight := fun o => match o with
        | none => 1 - M ^ 2 / m.second
        | some j => m.first j * M / m.second
      ray := fun o => o.getD anchor
      radius := fun o => match o with | none => 0 | some _ => m.second / M
      weight_nonneg := by
        intro o
        cases o with
        | none => linarith
        | some j => exact div_nonneg (mul_nonneg (m.nonneg j) (le_of_lt hM)) (le_of_lt hQ)
      radius_nonneg := by
        intro o
        cases o with
        | none => exact le_refl 0
        | some j => exact div_nonneg (le_of_lt hQ) (le_of_lt hM)
      weight_sum := by
        rw [Fintype.sum_option, ← Finset.sum_div, ← Finset.sum_mul]
        change 1 - M ^ 2 / m.second + M * M / m.second = 1
        ring }
    have product : ∀ j, (m.first j * M / m.second) * (m.second / M) = m.first j := by
      intro j
      field_simp [ne_of_gt hM, ne_of_gt hQ]
      <;> ring
    refine ⟨p, ?_, ?_, ?_⟩
    · funext j
      simp [p, atomicFirst, Fintype.sum_option, mul_ite, product]
    · simp only [p, atomicSecond, Fintype.sum_option, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
      calc
        (∑ j, (m.first j * M / m.second) * (m.second / M) ^ 2) =
            ∑ j, m.first j * (m.second / M) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [pow_two, ← mul_assoc, product]
        _ = M * (m.second / M) := by rw [← Finset.sum_mul]; rfl
        _ = m.second := by field_simp [ne_of_gt hM]
    · intro j hj
      simp [p, hj]

theorem realize_moments {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second := by
  rcases realize_moments_with_support anchor m with ⟨p, hp, hq, _⟩
  exact ⟨p, hp, hq⟩

end

end UncertaintyPoolingChallenge

namespace UncertaintyPoolingChallenge

noncomputable section

theorem two_other_rays {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (j : R) :
    ∃ a b : R, a ≠ j ∧ b ≠ j ∧ a ≠ b := by
  have hcard : 1 < (Finset.univ.erase j : Finset R).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    omega
  rcases Finset.one_lt_card.mp hcard with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, b, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1, hab⟩

theorem third_ray {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (a b : R) : ∃ c : R, c ≠ a ∧ c ≠ b := by
  rcases two_other_rays many a with ⟨c, d, hca, hda, hcd⟩
  by_cases hcb : c = b
  · refine ⟨d, hda, ?_⟩
    intro hdb
    exact hcd (hcb.trans hdb.symm)
  · exact ⟨c, hca, hcb⟩

theorem two_total {R : Type*} [Fintype R] [DecidableEq R]
    (a b : R) (x y : ℝ) : total (twoFirst a b x y) = x + y := by
  simp [total, twoFirst, Finset.sum_add_distrib]

theorem two_fold_a {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) (x y : ℝ) :
    folded (twoFirst a b x y) a = x - y := by
  simp [folded, two_total, twoFirst, hab]
  ring

theorem two_fold_b {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) (x y : ℝ) :
    folded (twoFirst a b x y) b = y - x := by
  simp [folded, two_total, twoFirst, Ne.symm hab]
  ring

theorem two_fold_other {R : Type*} [Fintype R] [DecidableEq R]
    {a b j : R} (hja : j ≠ a) (hjb : j ≠ b) (x y : ℝ) :
    folded (twoFirst a b x y) j = -(x + y) := by
  simp [folded, two_total, twoFirst, hja, hjb]

theorem two_moments {R : Type*} [Fintype R] [DecidableEq R]
    (a b : R) (x y Q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsq : (x + y) ^ 2 ≤ Q) (hz : x + y = 0 → Q = 0) :
    ∃ m : Moments R, m.first = twoFirst a b x y ∧ m.second = Q := by
  refine ⟨{
    first := twoFirst a b x y
    second := Q
    nonneg := ?_
    sq_le := by simpa only [two_total] using hsq
    zero_second := by simpa only [two_total] using hz }, rfl, rfl⟩
  intro j
  unfold twoFirst
  split_ifs <;> linarith

theorem two_mean {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : y ≤ x) : MeanScore (folded (twoFirst a b x y)) a (x - y) := by
  refine ⟨by linarith, ?_, ?_⟩
  · intro hz j
    by_cases hja : j = a
    · subst j
      rw [two_fold_a hab]
      linarith
    · by_cases hjb : j = b
      · subst j
        rw [two_fold_b hab]
        linarith
      · rw [two_fold_other hja hjb]
        linarith
  · intro hp
    exact two_fold_a hab x y

theorem equal_two_center {R : Type*} [Fintype R] [DecidableEq R]
    {a b : R} (hab : a ≠ b) {x : ℝ} (hx : 0 ≤ x) (j : R) :
    MeanScore (folded (twoFirst a b x x)) j 0 := by
  have hm := two_mean hab hx hx (le_refl x)
  refine ⟨le_refl 0, ?_, ?_⟩
  · intro hz k
    exact hm.2.1 (sub_self x) k
  · intro h
    linarith

theorem study_sqrt_bounds {R : Type*} (s : Study R) :
    0 ≤ s.radius ^ 2 + s.variance ∧
      s.radius ≤ Real.sqrt (s.radius ^ 2 + s.variance) := by
  have hq : 0 ≤ s.radius ^ 2 + s.variance := add_nonneg (sq_nonneg _) s.variance_nonneg
  refine ⟨hq, ?_⟩
  have hs := Real.sqrt_nonneg (s.radius ^ 2 + s.variance)
  have heq := Real.sq_sqrt hq
  nlinarith [s.radius_nonneg, s.variance_nonneg]

theorem lower_le_upper {R : Type*} [DecidableEq R] (s : Study R) (j : R) :
    lowerScore s j ≤ upperScore s j := by
  unfold lowerScore upperScore
  split_ifs
  · exact le_refl _
  · have h := (study_sqrt_bounds s).2
    linarith

/-- Every value in the one-study folded-score interval is attained, with
the exact reported intrinsic mean and variance. The third ray is essential. -/
theorem attain_one_study_score_sparse {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (s : Study R) (j : R) (f : ℝ)
    (hl : lowerScore s j ≤ f) (hu : f ≤ upperScore s j) :
    ∃ m : Moments R, Compatible s m ∧ folded m.first j = f ∧ TwoSupported m := by
  let Q := s.radius ^ 2 + s.variance
  have hQ : 0 ≤ Q := (study_sqrt_bounds s).1
  have hsQ : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
  have hspos := Real.sqrt_nonneg Q
  by_cases active : 0 < s.radius ∧ s.ray = j
  · have hf : f = s.radius := by
      have h1 : f ≤ s.radius := by simpa [upperScore, active] using hu
      have h2 : s.radius ≤ f := by simpa [lowerScore, active] using hl
      exact le_antisymm h1 h2
    rcases third_ray many j j with ⟨b, hbj, _⟩
    rcases two_moments j b s.radius 0 Q s.radius_nonneg (le_refl 0)
      (by dsimp [Q]; nlinarith [s.variance_nonneg])
      (by intro h; linarith [active.1]) with ⟨m, hm, hq⟩
    refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
    · change MeanScore (folded m.first) s.ray s.radius
      rw [hm, active.2]
      simpa using two_mean (Ne.symm hbj) s.radius_nonneg (le_refl 0) s.radius_nonneg
    · rw [hm, two_fold_a (Ne.symm hbj)]
      simpa [hf]
    · exact ⟨j, b, s.radius, 0, hm⟩
  · have hlf : -Real.sqrt Q ≤ f := by simpa [lowerScore, active, Q] using hl
    have huf : f ≤ -s.radius := by simpa [upperScore, active] using hu
    by_cases hr : s.radius = 0
    · have hnon : f ≤ 0 := by simpa [hr] using huf
      by_cases hf : f = 0
      · rcases third_ray many j j with ⟨b, hbj, _⟩
        let x := Real.sqrt Q / 2
        have hx : 0 ≤ x := by dsimp [x]; positivity
        rcases two_moments j b x x Q hx hx
          (by dsimp [x]; nlinarith [hsQ])
          (by intro hz; dsimp [x] at hz; nlinarith [hsQ]) with ⟨m, hm, hq⟩
        refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
        · change MeanScore (folded m.first) s.ray s.radius
          rw [hm, hr]
          exact equal_two_center (Ne.symm hbj) hx s.ray
        · rw [hm, two_fold_a (Ne.symm hbj)]
          simp [hf]
        · exact ⟨j, b, x, x, hm⟩
      · have hfp : f < 0 := lt_of_le_of_ne hnon hf
        rcases two_other_rays many j with ⟨a, b, haj, hbj, hab⟩
        let x := -f / 2
        have hx : 0 ≤ x := by dsimp [x]; linarith
        have hsq : (x + x) ^ 2 ≤ Q := by
          dsimp [x]
          nlinarith [hsQ, hlf]
        rcases two_moments a b x x Q hx hx hsq
          (by intro hz; dsimp [x] at hz; linarith) with ⟨m, hm, hq⟩
        refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
        · change MeanScore (folded m.first) s.ray s.radius
          rw [hm, hr]
          exact equal_two_center hab hx s.ray
        · rw [hm, two_fold_other (Ne.symm haj) (Ne.symm hbj)]
          dsimp [x]
          ring
        · exact ⟨a, b, x, x, hm⟩
    · have hrp : 0 < s.radius := lt_of_le_of_ne s.radius_nonneg (Ne.symm hr)
      have hkj : s.ray ≠ j := by intro h; exact active ⟨hrp, h⟩
      rcases third_ray many s.ray j with ⟨b, hbk, hbj⟩
      let x := (-f + s.radius) / 2
      let y := (-f - s.radius) / 2
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hy : 0 ≤ y := by dsimp [y]; linarith
      have hyx : y ≤ x := by dsimp [x, y]; linarith
      have hxy : x + y = -f := by dsimp [x, y]; ring
      have hdiff : x - y = s.radius := by dsimp [x, y]; ring
      have hsq : (x + y) ^ 2 ≤ Q := by
        rw [hxy]
        nlinarith [hsQ, hlf]
      rcases two_moments s.ray b x y Q hx hy hsq
        (by intro hz; rw [hxy] at hz; linarith) with ⟨m, hm, hq⟩
      refine ⟨m, ⟨?_, hq⟩, ?_, ?_⟩
      · change MeanScore (folded m.first) s.ray s.radius
        rw [hm, ← hdiff]
        exact two_mean (Ne.symm hbk) hx hy hyx
      · rw [hm, two_fold_other (Ne.symm hkj) (Ne.symm hbj), hxy]
        ring
      · exact ⟨s.ray, b, x, y, hm⟩

theorem attain_one_study_score {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (s : Study R) (j : R) (f : ℝ)
    (hl : lowerScore s j ≤ f) (hu : f ≤ upperScore s j) :
    ∃ m : Moments R, Compatible s m ∧ folded m.first j = f := by
  rcases attain_one_study_score_sparse many s j f hl hu with ⟨m, hm, hf, _⟩
  exact ⟨m, hm, hf⟩

theorem upper_pool_valid {I R : Type*} [Fintype I] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : I → Study R) :
    ScoreValid (upperPool w s) := by
  intro j k hjk
  have each : ∀ i, upperScore (s i) j + upperScore (s i) k ≤ 0 := by
    intro i
    by_cases hj : 0 < (s i).radius ∧ (s i).ray = j
    · by_cases hk : 0 < (s i).radius ∧ (s i).ray = k
      · exact False.elim (hjk (hj.2.symm.trans hk.2))
      · simp [upperScore, hj, hk, hjk, Ne.symm hjk]
    · by_cases hk : 0 < (s i).radius ∧ (s i).ray = k
      · simp [upperScore, hj, hk, hjk, Ne.symm hjk]
      · simp only [upperScore, ite_eq_right hj, ite_eq_right hk]
        linarith [(s i).radius_nonneg]
  unfold upperPool
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i hi
  have h := mul_nonpos_of_nonneg_of_nonpos (hw i) (each i)
  nlinarith

theorem pooled_lower_le_upper {I R : Type*} [Fintype I] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : I → Study R) (j : R) :
    lowerPool w s j ≤ upperPool w s j := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (lower_le_upper (s i) j) (hw i)

theorem interval_mix {L U t : ℝ} (hL : L ≤ t) (hU : t ≤ U) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * L + θ * U = t := by
  by_cases heq : U = L
  · refine ⟨0, le_refl 0, by norm_num, ?_⟩
    linarith
  · have hd : 0 < U - L := sub_pos.mpr (lt_of_le_of_ne (hL.trans hU) (Ne.symm heq))
    refine ⟨(t - L) / (U - L), div_nonneg (by linarith) (le_of_lt hd), ?_, ?_⟩
    · apply (div_le_iff₀ hd).mpr
      linarith
    · field_simp [ne_of_gt hd]
      ring

theorem attain_pooled_score_sparse {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : I → Study R) (j : R) (t : ℝ)
    (hL : lowerPool w s j ≤ t) (hU : t ≤ upperPool w s j) :
    ∃ m : I → Moments R, (∀ i, Compatible (s i) (m i)) ∧
      poolScore w m j = t ∧ ∀ i, TwoSupported (m i) := by
  classical
  rcases interval_mix hL hU with ⟨θ, hθ0, hθ1, hθ⟩
  let f : I → ℝ := fun i => (1 - θ) * lowerScore (s i) j + θ * upperScore (s i) j
  have hlo : ∀ i, lowerScore (s i) j ≤ f i := by
    intro i
    have hp := mul_nonneg hθ0 (sub_nonneg.mpr (lower_le_upper (s i) j))
    dsimp [f]
    nlinarith
  have hhi : ∀ i, f i ≤ upperScore (s i) j := by
    intro i
    have hp := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr (lower_le_upper (s i) j))
    dsimp [f]
    nlinarith
  choose m hm hf hs using fun i => attain_one_study_score_sparse many (s i) j (f i) (hlo i) (hhi i)
  refine ⟨m, hm, ?_, hs⟩
  unfold poolScore
  simp_rw [hf]
  calc
    (∑ i, w i * f i) =
        (1 - θ) * lowerPool w s j + θ * upperPool w s j := by
      unfold f lowerPool upperPool
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = t := hθ

theorem attain_pooled_score {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : I → Study R) (j : R) (t : ℝ)
    (hL : lowerPool w s j ≤ t) (hU : t ≤ upperPool w s j) :
    ∃ m : I → Moments R, (∀ i, Compatible (s i) (m i)) ∧ poolScore w m j = t := by
  rcases attain_pooled_score_sparse many hw s j t hL hU with ⟨m, hm, hf, _⟩
  exact ⟨m, hm, hf⟩

/-- The complete sharp identification interval on the unique possible ray. -/
theorem sharp_identification_interval {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : I → Study R) (j : R) (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ m : I → Moments R, (∀ i, Compatible (s i) (m i)) ∧ MeanScore (poolScore w m) j t) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  constructor
  · rintro ⟨m, hm, ht⟩
    have bounds := pooled_score_bounds hw hm j
    by_cases hz : t = 0
    · have hf := ht.2.1 hz j
      refine ⟨max_le (by linarith) (by linarith), ?_⟩
      linarith
    · have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      have heq := ht.2.2 hp
      exact ⟨max_le ht.1 (by linarith), by linarith⟩
  · rintro ⟨hl, hu⟩
    have ht : 0 ≤ t := le_trans (le_max_left _ _) hl
    have hL : lowerPool w s j ≤ t := le_trans (le_max_right _ _) hl
    rcases attain_pooled_score many hw s j t hL hu with ⟨m, hm, hf⟩
    refine ⟨m, hm, ht, ?_, ?_⟩
    · intro hz k
      by_cases hkj : k = j
      · subst k; linarith
      · have hk := (pooled_score_bounds hw hm k).2
        have hpair := upper_pool_valid hw s j k (Ne.symm hkj)
        linarith
    · intro hp
      exact hf

theorem no_ray_flip {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : I → Study R}
    {m : I → Moments R} (hm : ∀ i, Compatible (s i) (m i))
    {j k : R} (win : 0 < upperPool w s j) {t : ℝ}
    (ht : MeanScore (poolScore w m) k t) : t = 0 ∨ k = j := by
  by_cases hz : t = 0
  · exact Or.inl hz
  · right
    by_contra hkj
    have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hf := ht.2.2 hp
    have hk := (pooled_score_bounds hw hm k).2
    have hpair := upper_pool_valid hw s j k (Ne.symm hkj)
    linarith

theorem origin_is_identified {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : I → Study R}
    {m : I → Moments R} (hm : ∀ i, Compatible (s i) (m i))
    (flat : ∀ j, upperPool w s j ≤ 0) (j : R) :
    MeanScore (poolScore w m) j 0 := by
  refine ⟨le_refl 0, ?_, ?_⟩
  · intro hz k
    exact le_trans (pooled_score_bounds hw hm k).2 (flat k)
  · intro h
    linarith

end

end UncertaintyPoolingChallenge

namespace UncertaintyPoolingChallenge

noncomputable section

theorem atomic_moment_record {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) :
    ∃ m : Moments R, m.first = atomicFirst p ∧ m.second = atomicSecond p := by
  refine ⟨{
    first := atomicFirst p
    second := atomicSecond p
    nonneg := atomic_first_nonneg p
    sq_le := (atomic_moment_feasible p).1
    zero_second := (atomic_moment_feasible p).2 }, rfl, rfl⟩

theorem atomic_risk_matches {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) (m : Moments R)
    (hfirst : m.first = atomicFirst p) (hsecond : m.second = atomicSecond p)
    (j : R) (r : ℝ) : atomicRisk p j r = risk m j r := by
  rw [atomic_risk_formula]
  simp only [risk, hfirst, hsecond]

theorem mean_risk_value {R : Type*} [Fintype R]
    {m : Moments R} {j : R} {r : ℝ} (hm : MeanAt m j r) :
    risk m j r = m.second - r ^ 2 := by
  by_cases hr : r = 0
  · simp [risk, hr]
  · have hp : 0 < r := lt_of_le_of_ne hm.1 (Ne.symm hr)
    have hf := hm.2.2 hp
    simp only [risk, hf]
    ring

theorem atomic_summary_iff_compatible {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : Study R) (p : AtomicLaw A R) (m : Moments R)
    (hfirst : m.first = atomicFirst p) (hsecond : m.second = atomicSecond p) :
    AtomicSummary s p ↔ Compatible s m := by
  have heq := atomic_risk_matches p m hfirst hsecond
  constructor
  · rintro ⟨hmin, hvar⟩
    have hm : MeanAt m s.ray s.radius :=
      (mean_iff_risk_minimum m s.ray s.radius s.radius_nonneg).mpr (by
        intro k t ht
        simpa only [heq] using hmin k t ht)
    have hv := mean_risk_value hm
    rw [heq] at hvar
    exact ⟨hm, by linarith⟩
  · intro hm
    refine ⟨?_, ?_⟩
    · intro k t ht
      rw [heq, heq]
      exact (mean_iff_risk_minimum m s.ray s.radius s.radius_nonneg).mp hm.1 k t ht
    · rw [heq]
      exact summary_risk_value hm

theorem atomic_pool_mean_iff_score {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (p : I → AtomicLaw A R) (m : I → Moments R)
    (hfirst : ∀ i, (m i).first = atomicFirst (p i))
    (hsecond : ∀ i, (m i).second = atomicSecond (p i)) (j : R) (r : ℝ) :
    AtomicPoolMean w p j r ↔ MeanScore (poolScore w m) j r := by
  have heq : ∀ k t, atomicPooledRisk w p k t =
      (∑ i, w i * (m i).second) + t ^ 2 - 2 * t * poolScore w m k := by
    intro k t
    have hh : atomicPooledRisk w p k t = pooledRisk w m k t := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [atomic_risk_matches (p i) (m i) (hfirst i) (hsecond i)]
    rw [hh, pooled_risk_formula hnorm]
  constructor
  · rintro ⟨hr, hmin⟩
    apply minimizes_mean_score hr
    intro k t ht
    simpa only [heq] using hmin k t ht
  · intro hm
    refine ⟨hm.1, ?_⟩
    intro k t ht
    rw [heq, heq]
    exact mean_score_minimizes (pool_score_valid hw m) hm _ k t ht

/-- Headline theorem for actual finite probability laws and the normalized
pooled squared-distance risk. Extremizers need at most |R|+1 atoms per study. -/
theorem sharp_atomic_identification {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ p : I → AtomicLaw (Option R) R,
      (∀ i, AtomicSummary (s i) (p i)) ∧ AtomicPoolMean w p j t) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  classical
  constructor
  · rintro ⟨p, hp, ht⟩
    choose m hm1 hm2 using fun i => atomic_moment_record (p i)
    have hc : ∀ i, Compatible (s i) (m i) := fun i =>
      (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
    have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 j t).mp ht
    exact (sharp_identification_interval many hw s j win t).mp ⟨m, hc, hs⟩
  · intro h
    rcases (sharp_identification_interval many hw s j win t).mpr h with ⟨m, hm, ht⟩
    choose p hp1 hp2 using fun i => realize_moments (s i).ray (m i)
    have heq1 : ∀ i, (m i).first = atomicFirst (p i) := fun i => (hp1 i).symm
    have heq2 : ∀ i, (m i).second = atomicSecond (p i) := fun i => (hp2 i).symm
    refine ⟨p, ?_, ?_⟩
    · intro i
      exact (atomic_summary_iff_compatible (s i) (p i) (m i) (heq1 i) (heq2 i)).mpr (hm i)
    · exact (atomic_pool_mean_iff_score hw hnorm p m heq1 heq2 j t).mpr ht

/-- Necessity applies to arbitrary finite input support, not just the canonical
small-support extremizers used by the existence theorem. -/
theorem arbitrary_atomic_bounds {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i)) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) (ht : AtomicPoolMean w p j t) :
    max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  classical
  choose m hm1 hm2 using fun i => atomic_moment_record (p i)
  have hc : ∀ i, Compatible (s i) (m i) := fun i =>
    (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
  have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 j t).mp ht
  exact (sharp_identification_interval many hw s j win t).mp ⟨m, hc, hs⟩

/-- The no-ray-flip conclusion also holds for actual finite input laws. -/
theorem atomic_no_ray_flip {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    {s : I → Study R} (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i)) {j k : R}
    (win : 0 < upperPool w s j) {t : ℝ} (ht : AtomicPoolMean w p k t) :
    t = 0 ∨ k = j := by
  classical
  choose m hm1 hm2 using fun i => atomic_moment_record (p i)
  have hc : ∀ i, Compatible (s i) (m i) := fun i =>
    (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
  have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 k t).mp ht
  exact no_ray_flip hw hc win hs

/-- If all upper scores are nonpositive, the origin is the only pooled
point minimizing the actual normalized squared-distance risk. -/
theorem atomic_origin_identified {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    {s : I → Study R} (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i))
    (flat : ∀ j, upperPool w s j ≤ 0) (j : R) :
    AtomicPoolMean w p j 0 ∧ ∀ k t, AtomicPoolMean w p k t → t = 0 := by
  classical
  choose m hm1 hm2 using fun i => atomic_moment_record (p i)
  have hc : ∀ i, Compatible (s i) (m i) := fun i =>
    (atomic_summary_iff_compatible (s i) (p i) (m i) (hm1 i) (hm2 i)).mp (hp i)
  constructor
  · exact (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 j 0).mpr
      (origin_is_identified hw hc flat j)
  · intro k t ht
    have hs := (atomic_pool_mean_iff_score hw hnorm p m hm1 hm2 k t).mp ht
    by_contra hn
    have hpos : 0 < t := lt_of_le_of_ne hs.1 (Ne.symm hn)
    have heq := hs.2.2 hpos
    have hupper := (pooled_score_bounds hw hc k).2
    have hflat := flat k
    linarith

end

end UncertaintyPoolingChallenge

namespace UncertaintyPoolingChallenge

noncomputable section

theorem realize_two_supported {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) (hs : TwoSupported m) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second ∧ ThreeAtomic p := by
  rcases realize_moments_with_support anchor m with ⟨p, hp, hq, hzero⟩
  refine ⟨p, hp, hq, ?_⟩
  rcases hs with ⟨a, b, x, y, hm⟩
  refine ⟨a, b, ?_⟩
  intro k hka hkb
  apply hzero
  rw [hm]
  simp [twoFirst, hka, hkb]

/-- The sparsity predicate certifies an actual support-size bound, not just a
choice of index set containing many zero-weight placeholders. -/
theorem three_atomic_card {R : Type*} [Fintype R] [DecidableEq R]
    (p : AtomicLaw (Option R) R) (hs : ThreeAtomic p) :
    (Finset.univ.filter (fun a => p.weight a ≠ 0)).card ≤ 3 := by
  classical
  rcases hs with ⟨a, b, h⟩
  have hsub : Finset.univ.filter (fun o => p.weight o ≠ 0) ⊆
      ({none, some a, some b} : Finset (Option R)) := by
    intro o ho
    cases o with
    | none => simp
    | some k =>
      by_cases hka : k = a
      · simp [hka]
      · by_cases hkb : k = b
        · simp [hkb]
        · exact False.elim ((Finset.mem_filter.mp ho).2 (h k hka hkb))
  have hcard : ({none, some a, some b} : Finset (Option R)).card ≤ 3 := by
    by_cases hab : a = b
    · subst b
      simp
    · simp [hab]
  exact le_trans (Finset.card_le_card hsub) hcard

/-- Every point of the sharp interval admits at most three nonzero-weight
atoms per study, independently of the number of pages. -/
theorem sharp_three_atom_identification {I R : Type*}
    [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ p : I → AtomicLaw (Option R) R,
      (∀ i, AtomicSummary (s i) (p i)) ∧ AtomicPoolMean w p j t ∧
      ∀ i, ThreeAtomic (p i)) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  classical
  constructor
  · rintro ⟨p, hp, ht, _⟩
    exact (sharp_atomic_identification many hw hnorm s j win t).mp ⟨p, hp, ht⟩
  · rintro ⟨hl, hu⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) hl
    have hL : lowerPool w s j ≤ t := le_trans (le_max_right _ _) hl
    rcases attain_pooled_score_sparse many hw s j t hL hu with ⟨m, hm, hf, hs⟩
    have hmean : MeanScore (poolScore w m) j t := by
      refine ⟨ht0, ?_, ?_⟩
      · intro hz k
        by_cases hkj : k = j
        · subst k
          linarith
        · have hk := (pooled_score_bounds hw hm k).2
          have hpair := upper_pool_valid hw s j k (Ne.symm hkj)
          linarith
      · intro hp
        exact hf
    choose p hp1 hp2 hps using fun i => realize_two_supported (s i).ray (m i) (hs i)
    have heq1 : ∀ i, (m i).first = atomicFirst (p i) := fun i => (hp1 i).symm
    have heq2 : ∀ i, (m i).second = atomicSecond (p i) := fun i => (hp2 i).symm
    refine ⟨p, ?_, ?_, hps⟩
    · intro i
      exact (atomic_summary_iff_compatible (s i) (p i) (m i) (heq1 i) (heq2 i)).mpr (hm i)
    · exact (atomic_pool_mean_iff_score hw hnorm p m heq1 heq2 j t).mpr hmean

end

end UncertaintyPoolingChallenge

namespace UncertaintyPoolingChallenge

noncomputable section

theorem point_moments {R : Type*} [Fintype R] [DecidableEq R]
    (j : R) (r : ℝ) (hr : 0 ≤ r) :
    ∃ m : Moments R, m.second = r ^ 2 ∧
      ∀ k, folded m.first k = if k = j then r else -r := by
  rcases two_moments j j r 0 (r ^ 2) hr (le_refl 0) (by simp)
    (by intro h; simp_all) with ⟨m, hm, hq⟩
  refine ⟨m, hq, ?_⟩
  intro k
  rw [hm]
  by_cases hk : k = j
  · subst k
    simp [folded, two_total, twoFirst]
    ring
  · simp [folded, two_total, twoFirst, hk]

/-- Folded first moments characterize universal pooling equivalence exactly.
Half-mixtures with a single sufficiently distant point already separate them. -/
theorem universal_pooling_iff_folded {R : Type*} [Fintype R] [DecidableEq R]
    (m n : Moments R) :
    UniversallyPoolEquivalent m n ↔ ∀ j, folded m.first j = folded n.first j := by
  constructor
  · intro h j
    let R0 := |folded m.first j| + 1
    have hR : 0 ≤ R0 := by dsimp [R0]; positivity
    rcases point_moments j R0 hR with ⟨z, hzQ, hz⟩
    let t := (folded m.first j + R0) / 2
    have ht : 0 < t := by
      have hneg := neg_abs_le (folded m.first j)
      dsimp [t, R0]
      linarith
    have hmean : MeanScore
        (fun k => (1 / 2 : ℝ) * folded m.first k + (1 - 1 / 2) * folded z.first k) j t := by
      refine ⟨le_of_lt ht, ?_, ?_⟩
      · intro hzero; linarith
      · intro hp
        dsimp only
        rw [hz j, ite_eq_left rfl]
        dsimp [t]
        ring
    have hother := (h z (1 / 2) (by norm_num) (by norm_num) j t).mp hmean
    have heq := hother.2.2 ht
    dsimp only at heq
    rw [hz j, ite_eq_left rfl] at heq
    dsimp [t] at heq
    linarith
  · intro h z w hw0 hw1 j r
    have heq : (fun k => w * folded m.first k + (1 - w) * folded z.first k) =
        (fun k => w * folded n.first k + (1 - w) * folded z.first k) := by
      funext k
      rw [h k]
    rw [heq]

theorem spider_zero_left {R : Type*} [DecidableEq R] (j k : R) {s : ℝ} (hs : 0 ≤ s) :
    spiderDist j 0 k s = s := by
  unfold spiderDist
  split_ifs <;> simp [abs_of_nonneg hs]

theorem spider_zero_right {R : Type*} [DecidableEq R] (j k : R) {r : ℝ} (hr : 0 ≤ r) :
    spiderDist j r k 0 = r := by
  unfold spiderDist
  split_ifs <;> simp [abs_of_nonneg hr]

/-- A sharp deterministic confidence-transfer bound. Both score vectors must
be valid; empirical folded scores satisfy this condition automatically. -/
theorem score_lipschitz {R : Type*} [DecidableEq R]
    {f g : R → ℝ} (hf : ScoreValid f) (hg : ScoreValid g)
    {j k : R} {r s η : ℝ} (hη : 0 ≤ η)
    (hm : MeanScore f j r) (hn : MeanScore g k s)
    (close : ∀ l, |f l - g l| ≤ η) : spiderDist j r k s ≤ η := by
  by_cases hr : r = 0
  · rw [hr, spider_zero_left j k hn.1]
    by_cases hs : s = 0
    · simpa [hs] using hη
    · have hsp : 0 < s := lt_of_le_of_ne hn.1 (Ne.symm hs)
      have hfk := hm.2.1 hr k
      have hgk := hn.2.2 hsp
      have hlow := (abs_le.mp (close k)).1
      linarith
  · have hrp : 0 < r := lt_of_le_of_ne hm.1 (Ne.symm hr)
    by_cases hs : s = 0
    · rw [hs, spider_zero_right j k hm.1]
      have hfj := hm.2.2 hrp
      have hgj := hn.2.1 hs j
      have hupp := (abs_le.mp (close j)).2
      linarith
    · have hsp : 0 < s := lt_of_le_of_ne hn.1 (Ne.symm hs)
      have hfj := hm.2.2 hrp
      have hgk := hn.2.2 hsp
      by_cases hjk : j = k
      · subst k
        simpa [spiderDist, hfj, hgk] using close j
      · have hpair := hf j k hjk
        have hlow := (abs_le.mp (close k)).1
        simp only [spiderDist, if_neg hjk]
        linarith

/-- Point laws attain the Lipschitz constant one exactly. -/
theorem score_lipschitz_sharp {R : Type*} [Fintype R] [DecidableEq R]
    (j : R) (η : ℝ) (hη : 0 ≤ η) :
    ∃ m n : Moments R, MeanAt m j η ∧ MeanAt n j 0 ∧
      (∀ k, |folded m.first k - folded n.first k| = η) ∧
      spiderDist j η j 0 = η := by
  rcases point_moments j η hη with ⟨m, hmQ, hm⟩
  rcases point_moments j 0 (le_refl 0) with ⟨n, hnQ, hn⟩
  refine ⟨m, n, ?_, ?_, ?_, ?_⟩
  · refine ⟨hη, ?_, ?_⟩
    · intro hz k
      rw [hm]
      simp [hz]
    · intro hp
      rw [hm]
      simp
  · refine ⟨le_refl 0, ?_, ?_⟩
    · intro hz k
      rw [hn]
      simp
    · intro hp
      linarith
  · intro k
    rw [hm, hn]
    by_cases hk : k = j <;> simp [hk, abs_of_nonneg hη]
  · simp [spiderDist, abs_of_nonneg hη]

/-- Calibration is an explicit premise, not inferred from an identification
interval or from an arbitrary choice of uncertainty distribution. -/
theorem confidence_transfer {Ω R : Type*} [MeasurableSpace Ω] [DecidableEq R]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {f : R → ℝ} {g : Ω → R → ℝ} (hf : ScoreValid f)
    (hg : ∀ ω, ScoreValid (g ω)) {j : R} {r η : ℝ}
    {k : Ω → R} {s : Ω → ℝ} (hη : 0 ≤ η)
    (hm : MeanScore f j r) (hn : ∀ ω, MeanScore (g ω) (k ω) (s ω))
    {α : ENNReal}
    (calibrated : 1 - α ≤ μ {ω | ∀ l, |f l - g ω l| ≤ η}) :
    1 - α ≤ μ {ω | spiderDist j r (k ω) (s ω) ≤ η} := by
  apply le_trans calibrated
  apply MeasureTheory.measure_mono
  intro ω hω
  exact score_lipschitz hf (hg ω) hη hm (hn ω) hω

end

end UncertaintyPoolingChallenge

namespace UncertaintyPoolingChallenge

noncomputable section

theorem line_folded_opposite (m : Moments (Fin 2)) :
    folded m.first 0 + folded m.first 1 = 0 := by
  simp [folded, total, Fin.sum_univ_two]
  ring

/-- The two-page line has no uncertainty-induced shrinkage. -/
theorem line_summary_exact (s : Study (Fin 2)) (m : Moments (Fin 2))
    (h : Compatible s m) (j : Fin 2) : folded m.first j = upperScore s j := by
  have hop := line_folded_opposite m
  by_cases hr : s.radius = 0
  · have h0 := h.1.2.1 hr 0
    have h1 := h.1.2.1 hr 1
    have hz0 : folded m.first 0 = 0 := by linarith
    have hz1 : folded m.first 1 = 0 := by linarith
    fin_cases j <;> simp [upperScore, hr, hz0, hz1]
  · have hp : 0 < s.radius := lt_of_le_of_ne s.radius_nonneg (Ne.symm hr)
    have hf := h.1.2.2 hp
    by_cases hj : s.ray = j
    · rw [← hj, hf]
      simp [upperScore, hp]
    · have hsum : folded m.first s.ray + folded m.first j = 0 := by
        have hk : s.ray = 0 ∨ s.ray = 1 := by omega
        have hjs : j = 0 ∨ j = 1 := by omega
        rcases hk with hk | hk <;> rcases hjs with hjs | hjs
        · exact False.elim (hj (hk.trans hjs.symm))
        · simpa [hk, hjs] using hop
        · simpa [hk, hjs, add_comm] using hop
        · exact False.elim (hj (hk.trans hjs.symm))
      have hout : folded m.first j = -s.radius := by linarith
      simp [upperScore, hp, hj, hout]

/-- Arbitrarily many resolved factors have the Cartesian product of the sharp
one-factor intervals. These are marginal constraints, not independence
assumptions on the observed laws. -/
theorem product_sharp_intervals {I F : Type*} {R : F → Type*}
    [Fintype I] [∀ a, Fintype (R a)] [∀ a, DecidableEq (R a)]
    (many : ∀ a, 3 ≤ Fintype.card (R a)) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : (i : I) → (a : F) → Study (R a)) (j : (a : F) → R a)
    (win : ∀ a, 0 < upperPool w (fun i => s i a) (j a))
    (t : F → ℝ) :
    (∃ m : (i : I) → (a : F) → Moments (R a),
      (∀ i a, Compatible (s i a) (m i a)) ∧
      ∀ a, MeanScore (poolScore w (fun i => m i a)) (j a) (t a)) ↔
    ∀ a, max 0 (lowerPool w (fun i => s i a) (j a)) ≤ t a ∧
      t a ≤ upperPool w (fun i => s i a) (j a) := by
  classical
  constructor
  · rintro ⟨m, hm, ht⟩ a
    exact (sharp_identification_interval (many a) hw (fun i => s i a) (j a) (win a) (t a)).mp
      ⟨fun i => m i a, fun i => hm i a, ht a⟩
  · intro h
    have each : ∀ a, ∃ m : I → Moments (R a),
        (∀ i, Compatible (s i a) (m i)) ∧ MeanScore (poolScore w m) (j a) (t a) := by
      intro a
      exact (sharp_identification_interval (many a) hw (fun i => s i a) (j a) (win a) (t a)).mpr (h a)
    choose m hm ht using each
    exact ⟨fun i a => m a i, fun i a => hm a i, ht⟩

/-- Squared product risk separates; correlations do not appear in this identity. -/
theorem product_risk_minimum {F : Type*} {R : F → Type*}
    [Fintype F] [∀ a, DecidableEq (R a)]
    {f : (a : F) → R a → ℝ} (valid : ∀ a, ScoreValid (f a))
    (Q : F → ℝ) {j : (a : F) → R a} {r : F → ℝ}
    (hm : ∀ a, MeanScore (f a) (j a) (r a))
    (k : (a : F) → R a) (t : F → ℝ) (ht : ∀ a, 0 ≤ t a) :
    (∑ a, (Q a + (r a) ^ 2 - 2 * r a * f a (j a))) ≤
      ∑ a, (Q a + (t a) ^ 2 - 2 * t a * f a (k a)) := by
  apply Finset.sum_le_sum
  intro a ha
  exact mean_score_minimizes (valid a) (hm a) (Q a) (k a) (t a) (ht a)

theorem product_score_bound {F : Type*} {R : F → Type*}
    [Fintype F] [∀ a, DecidableEq (R a)]
    {f g : (a : F) → R a → ℝ} (hf : ∀ a, ScoreValid (f a)) (hg : ∀ a, ScoreValid (g a))
    {j k : (a : F) → R a} {r s η : F → ℝ} (hη : ∀ a, 0 ≤ η a)
    (hm : ∀ a, MeanScore (f a) (j a) (r a))
    (hn : ∀ a, MeanScore (g a) (k a) (s a))
    (close : ∀ a l, |f a l - g a l| ≤ η a) :
    (∑ a, (spiderDist (j a) (r a) (k a) (s a)) ^ 2) ≤ ∑ a, (η a) ^ 2 := by
  apply Finset.sum_le_sum
  intro a ha
  have h := score_lipschitz (hf a) (hg a) (hη a) (hm a) (hn a) (close a)
  have hn0 : 0 ≤ spiderDist (j a) (r a) (k a) (s a) := by
    unfold spiderDist
    split_ifs
    · exact abs_nonneg _
    · exact add_nonneg (hm a).1 (hn a).1
  nlinarith

end

end UncertaintyPoolingChallenge
