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
open MeasureTheory

theorem mean_iff_risk_minimum {R : Type*} [Fintype R] [DecidableEq R]
    (m : Moments R) (j : R) (r : ℝ) (hr : 0 ≤ r) :
    MeanAt m j r ↔ ∀ k t, 0 ≤ t → risk m j r ≤ risk m k t := by
  sorry

theorem atomic_moment_feasible {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) :
    (total (atomicFirst p)) ^ 2 ≤ atomicSecond p ∧
      (total (atomicFirst p) = 0 → atomicSecond p = 0) := by
  sorry

theorem realize_moments {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second := by
  sorry

theorem atomic_risk_formula {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) (r : ℝ) :
    atomicRisk p j r = atomicSecond p + r ^ 2 - 2 * r * folded (atomicFirst p) j := by
  sorry

theorem one_study_score_bounds {R : Type*} [Fintype R] [DecidableEq R]
    {s : Study R} {m : Moments R} (h : Compatible s m) (j : R) :
    lowerScore s j ≤ folded m.first j ∧ folded m.first j ≤ upperScore s j := by
  sorry

theorem attain_one_study_score_sparse {R : Type*} [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) (s : Study R) (j : R) (f : ℝ)
    (hl : lowerScore s j ≤ f) (hu : f ≤ upperScore s j) :
    ∃ m : Moments R, Compatible s m ∧ folded m.first j = f ∧ TwoSupported m := by
  sorry

theorem upper_pool_valid {I R : Type*} [Fintype I] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : I → Study R) :
    ScoreValid (upperPool w s) := by
  sorry

theorem pooled_score_bounds {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {s : I → Study R}
    {m : I → Moments R} (hc : ∀ i, Compatible (s i) (m i)) (j : R) :
    lowerPool w s j ≤ poolScore w m j ∧ poolScore w m j ≤ upperPool w s j := by
  sorry

theorem sharp_identification_interval {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : I → Study R) (j : R) (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ m : I → Moments R, (∀ i, Compatible (s i) (m i)) ∧ MeanScore (poolScore w m) j t) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  sorry

theorem atomic_summary_iff_compatible {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : Study R) (p : AtomicLaw A R) (m : Moments R)
    (hfirst : m.first = atomicFirst p) (hsecond : m.second = atomicSecond p) :
    AtomicSummary s p ↔ Compatible s m := by
  sorry

theorem atomic_pool_mean_iff_score {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (p : I → AtomicLaw A R) (m : I → Moments R)
    (hfirst : ∀ i, (m i).first = atomicFirst (p i))
    (hsecond : ∀ i, (m i).second = atomicSecond (p i)) (j : R) (r : ℝ) :
    AtomicPoolMean w p j r ↔ MeanScore (poolScore w m) j r := by
  sorry

theorem sharp_atomic_identification {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ p : I → AtomicLaw (Option R) R,
      (∀ i, AtomicSummary (s i) (p i)) ∧ AtomicPoolMean w p j t) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  sorry

theorem arbitrary_atomic_bounds {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i)) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) (ht : AtomicPoolMean w p j t) :
    max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  sorry

theorem atomic_no_ray_flip {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    {s : I → Study R} (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i)) {j k : R}
    (win : 0 < upperPool w s j) {t : ℝ} (ht : AtomicPoolMean w p k t) :
    t = 0 ∨ k = j := by
  sorry

theorem atomic_origin_identified {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R] [DecidableEq R]
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    {s : I → Study R} (p : I → AtomicLaw A R)
    (hp : ∀ i, AtomicSummary (s i) (p i))
    (flat : ∀ j, upperPool w s j ≤ 0) (j : R) :
    AtomicPoolMean w p j 0 ∧ ∀ k t, AtomicPoolMean w p k t → t = 0 := by
  sorry

theorem realize_two_supported {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) (hs : TwoSupported m) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second ∧ ThreeAtomic p := by
  sorry

theorem three_atomic_card {R : Type*} [Fintype R] [DecidableEq R]
    (p : AtomicLaw (Option R) R) (hs : ThreeAtomic p) :
    (Finset.univ.filter (fun a => p.weight a ≠ 0)).card ≤ 3 := by
  sorry

theorem sharp_three_atom_identification {I R : Type*}
    [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ p : I → AtomicLaw (Option R) R,
      (∀ i, AtomicSummary (s i) (p i)) ∧ AtomicPoolMean w p j t ∧
      ∀ i, ThreeAtomic (p i)) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  sorry

theorem point_moments {R : Type*} [Fintype R] [DecidableEq R]
    (j : R) (r : ℝ) (hr : 0 ≤ r) :
    ∃ m : Moments R, m.second = r ^ 2 ∧
      ∀ k, folded m.first k = if k = j then r else -r := by
  sorry

theorem universal_pooling_iff_folded {R : Type*} [Fintype R] [DecidableEq R]
    (m n : Moments R) :
    UniversallyPoolEquivalent m n ↔ ∀ j, folded m.first j = folded n.first j := by
  sorry

theorem score_lipschitz {R : Type*} [DecidableEq R]
    {f g : R → ℝ} (hf : ScoreValid f) (hg : ScoreValid g)
    {j k : R} {r s η : ℝ} (hη : 0 ≤ η)
    (hm : MeanScore f j r) (hn : MeanScore g k s)
    (close : ∀ l, |f l - g l| ≤ η) : spiderDist j r k s ≤ η := by
  sorry

theorem score_lipschitz_sharp {R : Type*} [Fintype R] [DecidableEq R]
    (j : R) (η : ℝ) (hη : 0 ≤ η) :
    ∃ m n : Moments R, MeanAt m j η ∧ MeanAt n j 0 ∧
      (∀ k, |folded m.first k - folded n.first k| = η) ∧
      spiderDist j η j 0 = η := by
  sorry

theorem confidence_transfer {Ω R : Type*} [MeasurableSpace Ω] [DecidableEq R]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {f : R → ℝ} {g : Ω → R → ℝ} (hf : ScoreValid f)
    (hg : ∀ ω, ScoreValid (g ω)) {j : R} {r η : ℝ}
    {k : Ω → R} {s : Ω → ℝ} (hη : 0 ≤ η)
    (hm : MeanScore f j r) (hn : ∀ ω, MeanScore (g ω) (k ω) (s ω))
    {α : ENNReal}
    (calibrated : 1 - α ≤ μ {ω | ∀ l, |f l - g ω l| ≤ η}) :
    1 - α ≤ μ {ω | spiderDist j r (k ω) (s ω) ≤ η} := by
  sorry

theorem line_summary_exact (s : Study (Fin 2)) (m : Moments (Fin 2))
    (h : Compatible s m) (j : Fin 2) : folded m.first j = upperScore s j := by
  sorry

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
  sorry

theorem product_risk_minimum {F : Type*} {R : F → Type*}
    [Fintype F] [∀ a, DecidableEq (R a)]
    {f : (a : F) → R a → ℝ} (valid : ∀ a, ScoreValid (f a))
    (Q : F → ℝ) {j : (a : F) → R a} {r : F → ℝ}
    (hm : ∀ a, MeanScore (f a) (j a) (r a))
    (k : (a : F) → R a) (t : F → ℝ) (ht : ∀ a, 0 ≤ t a) :
    (∑ a, (Q a + (r a) ^ 2 - 2 * r a * f a (j a))) ≤
      ∑ a, (Q a + (t a) ^ 2 - 2 * t a * f a (k a)) := by
  sorry

theorem product_score_bound {F : Type*} {R : F → Type*}
    [Fintype F] [∀ a, DecidableEq (R a)]
    {f g : (a : F) → R a → ℝ} (hf : ∀ a, ScoreValid (f a)) (hg : ∀ a, ScoreValid (g a))
    {j k : (a : F) → R a} {r s η : F → ℝ} (hη : ∀ a, 0 ≤ η a)
    (hm : ∀ a, MeanScore (f a) (j a) (r a))
    (hn : ∀ a, MeanScore (g a) (k a) (s a))
    (close : ∀ a l, |f a l - g a l| ≤ η a) :
    (∑ a, (spiderDist (j a) (r a) (k a) (s a)) ^ 2) ≤ ∑ a, (η a) ^ 2 := by
  sorry

end UncertaintyPoolingChallenge
