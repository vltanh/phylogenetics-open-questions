import Mathlib

noncomputable section

namespace IndelProfileChallenge
open Filter Set
open scoped Topology

/-- The signed diagonal coefficient without the substitution contrast. -/
def diagonal (rho b : ℝ) : ℝ := rho - (rho + 1) * b

/-- Exact finite word recurrence, with an arbitrary fixed contrast matrix. -/
def kernel {α : Type*} (b a c : ℝ) (R : α → α → ℝ) : List α → List α → ℝ
  | [], [] => 1
  | x :: xs, [] => b * kernel b a c R xs []
  | [], y :: ys => b * kernel b a c R [] ys
  | x :: xs, y :: ys =>
      b * kernel b a c R xs (y :: ys) +
      b * kernel b a c R (x :: xs) ys +
      (a + c * R x y) * kernel b a c R xs ys
termination_by xs ys => xs.length + ys.length

/-- Joint likelihood divided by the positive product of observed base frequencies. -/
def likelihood {α : Type*} (R : α → α → ℝ) (x y : List α)
    (rho b c : ℝ) : ℝ :=
  (1 - rho) * (1 - b) * kernel b (diagonal rho b) c R x y

/-- exp(-(mu-lambda)t), expressed in rho=lambda/mu and b=lambda*beta(t). -/
def decay (rho b : ℝ) : ℝ := (rho - b) / (rho * (1 - b))

/-- Survival probability of the original mortal link. -/
def survival (rho b : ℝ) : ℝ :=
  Real.exp (Real.log (decay rho b) / (1 - rho))

/-- The scalar c equals this quantity times the free substitution-mixture parameter. -/
def contrastCap (rho b : ℝ) : ℝ := rho * survival rho b * (1 - b)

def Admissible (rho b c : ℝ) : Prop :=
  0 < rho ∧ rho < 1 ∧ 0 < b ∧ b < rho ∧ 0 < c ∧ c < contrastCap rho b

abbrev Parameter := ℝ × ℝ × ℝ

def feasible : Set Parameter := {v | Admissible v.1 v.2.1 v.2.2}

def pointLikelihood {α : Type*} (R : α → α → ℝ) (x y : List α)
    (v : Parameter) : ℝ := likelihood R x y v.1 v.2.1 v.2.2

/-- Exact scaling curve; its domain contains a neighborhood of 1 at an interior point. -/
def scaledRho (rho b s : ℝ) : ℝ :=
  (s ^ 2 * diagonal rho b + s * b) / (1 - s * b)

def scalePoint (rho b c s : ℝ) : Parameter :=
  (scaledRho rho b s, s * b, s ^ 2 * c)

/-- Polynomial likelihood on the scaling curve, including its normalization. -/
def scalePolynomial (N : ℕ) (rho b H s : ℝ) : ℝ :=
  H * s ^ N * (1 - 2 * b * s - diagonal rho b * s ^ 2)

/-- The source's TKF91 insertion/deletion-ratio rule for total length N. -/
def calibratedRatio (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 2)

/-- One original residue, k+1 descendant residues; C is the total substitution contrast. -/
def oneRow (k : ℕ) (rho b p C : ℝ) : ℝ :=
  (1 - rho) * (1 - b) * b ^ k *
    (((k : ℝ) + 1) * rho * (1 - b) - ((k : ℝ) + 1) * b +
      ((k : ℝ) + 2) * b ^ 2 + C * rho * p * (1 - b))

/-- Sum over the extinct, surviving, and deleted-nonempty mortal-link cases. -/
def lineageSum (k : ℕ) (rho b p : ℝ) (ratios : Fin (k + 1) → ℝ) : ℝ :=
  (1 - rho) * rho *
    ((1 - b) * b ^ (k + 2) / rho +
      (1 - b) ^ 2 * b ^ k *
        (((k : ℝ) + 1) * (1 - p - b / rho) + p * ∑ j, ratios j))

def totalContrast (k : ℕ) (ratios : Fin (k + 1) → ℝ) : ℝ :=
  (∑ j, ratios j) - ((k : ℝ) + 1)

/-- Direction drho=1, db=v which eliminates all length-only first variation at rho=N/(N+2). -/
def correctionB (rho b : ℝ) : ℝ :=
  b * (1 - b) / (2 * rho - (rho + 1) * b)

/-- Classical logarithmic-mean remainder; negative for 0<u<1. -/
def logRemainder (u : ℝ) : ℝ := Real.log u + 2 * (1 - u) / (1 + u)

/-- Logarithmic derivative of survival along drho=1, db=v. -/
def survivalScore (rho b v : ℝ) : ℝ :=
  Real.log (decay rho b) / (1 - rho) ^ 2 +
    ((1 - v) / (rho - b) - 1 / rho + v / (1 - b)) / (1 - rho)

/-- Literal product-rule first variation of oneRow along (1,v,p*S). -/
def oneRowScore (k : ℕ) (rho b p C v S : ℝ) : ℝ :=
  (-(1 - b) * b ^ k - (1 - rho) * v * b ^ k +
      (1 - rho) * (1 - b) * (k : ℝ) * b ^ k * v / b) *
    (((k : ℝ) + 1) * rho * (1 - b) - ((k : ℝ) + 1) * b +
      ((k : ℝ) + 2) * b ^ 2 + C * rho * p * (1 - b)) +
  (1 - rho) * (1 - b) * b ^ k *
    (((k : ℝ) + 1) * (1 - b) - ((k : ℝ) + 1) * rho * v -
      ((k : ℝ) + 1) * v + 2 * ((k : ℝ) + 2) * b * v +
      C * (p * (1 - b) + rho * p * S * (1 - b) - rho * p * v))

/-- Pooled empirical frequency of the one-residue row's letter. -/
def pooledFrequency (m h : ℝ) : ℝ := (h + 1) / (m + 1)

def empiricalContrast (m h e : ℝ) : ℝ :=
  e * (h / pooledFrequency m h - m)

/-- The physical two-coordinate indel domain when substitution is held fixed. -/
def indelDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < z.1}

def conditionalLikelihood (k : ℕ) (C : ℝ) (z : ℝ × ℝ) : ℝ :=
  oneRow k z.1 z.2 (survival z.1 z.2) C

def conditionalCurve (rho b z : ℝ) : ℝ × ℝ :=
  (rho + z, b + correctionB rho b * z)

/-- A finite mixture of latent homology and substitution choices.
Weight is the probability before observing residues. Gain is their
likelihood ratio against independent pooled letters. -/
structure Histories (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  gain : ι → ℝ
  hits : ι → ℕ
  nonneg : ∀ i, 0 ≤ weight i
  mass : ∑ i, weight i ≤ 1
  gain_nonneg : ∀ i, 0 ≤ gain i
  gain_bound : ∀ i, gain i ≤ (32/15 : ℝ) ^ hits i

def pooledValue {ι : Type*} [Fintype ι] (H : Histories ι) : ℝ :=
  ∑ i, H.weight i * H.gain i

def shiftedValue {ι : Type*} [Fintype ι] (H : Histories ι) (k : ℕ) (h : ℝ) : ℝ :=
  (h ^ 30 * (16 - 15*h)^2)^k *
    ∑ i, H.weight i * H.gain i * (1 / h)^H.hits i

/-- Contribution from singleton fragments with no indel event. -/
def singletonContribution (k : ℕ) : ℝ :=
  (1 / 17) * ((16/17)^16 * (99/100)^16 * (9/5)^14 * (1/4)^2)^k *
    Real.exp (-((16*(k : ℝ) + (16*k+1)*(16/17)) / 1000))

/-- Latent identity and within-group draws on compatible histories.
Here all observed descendant letters are purines and the pooled
frequencies of A and G are each 15/32. -/
structure F84Counts (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  copies : ι → ℕ
  groups : ι → ℕ
  nonneg : ∀ i, 0 ≤ weight i
  mass : ∑ i, weight i ≤ 1

def F84Counts.history {ι : Type*} [Fintype ι] (F : F84Counts ι) : Histories ι where
  weight := F.weight
  gain i := (32/15)^F.copies i * (16/15)^F.groups i
  hits i := F.copies i + F.groups i
  nonneg := F.nonneg
  mass := F.mass
  gain_nonneg _ := by positivity
  gain_bound i := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

/-- Likelihood relative to independent pooled letters for both words.
The scalar h multiplies the pooled mass of each purine. -/
def countValue {ι : Type*} [Fintype ι] (F : F84Counts ι) (k : ℕ) (h : ℝ) : ℝ :=
  (h^30 * (16-15*h)^2)^k * ∑ i, F.weight i *
    ((32/15)/h)^F.copies i * ((16/15)/h)^F.groups i

def noChangeTerm (k : ℕ) (rho r time g w : ℝ) : ℝ :=
  (1-rho) * rho^(16*k) * (1-r)^(16*k) *
    Real.exp (-((16*(k : ℝ) + (16*k + 1)*rho)*time)) *
    ((1-g) + g*(1-w)*(16/15) + g*w*(32/15))^(14*k) * (1-g)^(2*k)

def fragmentRatio (k : ℕ) (r : ℝ) : ℝ :=
  (32*k*(1-r) - 4*r + Real.sqrt ((32*k*(1-r))^2 + 16*r)) /
    (2*(32*k+2)*(1-r))

/-- The first summand indexes matching sites of the unshifted word pair.
The second indexes its pyrimidine to purine mismatches. -/
abbrev Sites (k : ℕ) := Fin (14*k) ⊕ Fin (2*k)

structure RatePoint where
  rho : ℝ
  r : ℝ
  time : ℝ
  g : ℝ
  w : ℝ
  ratio : rho ∈ Ioo 0 1
  cont : r ∈ Ioo 0 1
  positive : 0 < time
  general : g ∈ Ioo 0 1
  within : w ∈ Ioo 0 1

def examplePoint : RatePoint where
  rho := 16/17
  r := 1/100
  time := 1/1000
  g := 3/4
  w := 15/16
  ratio := by norm_num
  cont := by norm_num
  positive := by norm_num
  general := by norm_num
  within := by norm_num

inductive Column where
  | inserted
  | cross
  | transition
  | identity

/-- Relative density of a general redraw or a new residue. -/
def independentPart (t : RatePoint) : Column → ℝ
  | .inserted => 1
  | _ => 1-t.g

/-- Coefficient of the inverse purine frequency. Given a within-group
redraw, either purine has conditional probability one half. -/
def informativePart (t : RatePoint) : Column → ℝ
  | .identity => t.g*(1-t.w)/2 + t.g*t.w
  | .transition => t.g*(1-t.w)/2
  | _ => 0

def singletonMass (k : ℕ) (t : RatePoint) : ℝ :=
  (1-t.rho) * t.rho^(16*k) * (1-t.r)^(16*k) *
    Real.exp (-((16*(k : ℝ) + (16*k + 1)*t.rho)*t.time))

/-- A distribution of indel outcomes before sampling letters. The
distinguished outcome consists of singleton fragments and no indels. -/
structure Pairings (ι : Type*) [Fintype ι] (k : ℕ) (t : RatePoint) where
  weight : ι → ℝ
  kind : ι → Sites k → Column
  nonneg : ∀ i, 0 ≤ weight i
  mass : ∑ i, weight i ≤ 1
  single : ι
  probability : weight single = singletonMass k t
  matching : ∀ j, kind single (.inl j) = .identity
  crossing : ∀ j, kind single (.inr j) = .cross

def siteValue {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) (h : ℝ) : ℝ :=
  (h^30 * (16-15*h)^2)^k * ∑ i, A.weight i *
    ∏ j, (informativePart t (A.kind i j) * ((32/15)/h) + independentPart t (A.kind i j))

def termWeight {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) (i : ι) (s : Finset (Sites k)) : ℝ :=
  A.weight i * (∏ j ∈ s, informativePart t (A.kind i j)) *
    ∏ j ∈ Finset.univ \ s, independentPart t (A.kind i j)

theorem column_bounds (t : RatePoint) (c : Column) :
    0 ≤ informativePart t c ∧ 0 ≤ independentPart t c ∧
    informativePart t c + independentPart t c ≤ 1 := by
  obtain ⟨hg, hg'⟩ := t.general
  obtain ⟨hw, hw'⟩ := t.within
  have hi := mul_nonneg hg.le (sub_nonneg.mpr hw'.le)
  have hj := mul_nonneg hg.le hw.le
  cases c <;> simp only [informativePart, independentPart] <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals linarith

theorem term_nonneg {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) (i : ι) (s : Finset (Sites k)) : 0 ≤ termWeight A i s := by
  apply mul_nonneg
  · exact mul_nonneg (A.nonneg i) (Finset.prod_nonneg fun j _ => (column_bounds t _).1)
  · exact Finset.prod_nonneg fun j _ => (column_bounds t _).2.1

theorem term_mass {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) :
    ∑ x : ι × Finset (Sites k), termWeight A x.1 x.2 ≤ 1 := by
  rw [Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum ?_) A.mass
  intro i _
  simp only [termWeight, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.powerset_univ, ← Finset.prod_add]
  apply mul_le_of_le_one_right (A.nonneg i)
  exact Finset.prod_le_one₀ (fun j _ => add_nonneg (column_bounds t _).1
    (column_bounds t _).2.1) (fun j _ => (column_bounds t _).2.2)

def siteCounts {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) : F84Counts (ι × Finset (Sites k)) where
  weight x := termWeight A x.1 x.2
  copies x := x.2.card
  groups _ := 0
  nonneg x := term_nonneg A x.1 x.2
  mass := term_mass A

open Filter Set
open scoped Topology

/-- The recurrence has weighted degree |x|+|y|: gaps have degree one, pairs degree two. -/
theorem kernel_homogeneous {α : Type*} (R : α → α → ℝ) (x y : List α)
    (b a c s : ℝ) :
    kernel (s * b) (s ^ 2 * a) (s ^ 2 * c) R x y =
      s ^ (x.length + y.length) * kernel b a c R x y := by
  induction x generalizing y with
  | nil =>
      induction y with
      | nil => simp [kernel]
      | cons y ys ih =>
          simp only [kernel, List.length_nil, List.length_cons, zero_add] at *
          rw [ih, pow_succ]
          ring
  | cons x xs ihx =>
      induction y with
      | nil =>
          simp only [kernel, List.length_nil, List.length_cons, add_zero]
          rw [ihx [], List.length_nil, add_zero, pow_succ]
          ring
      | cons y ys ihy =>
          simp only [kernel, List.length_cons]
          rw [ihx (y :: ys), ihy, ihx ys]
          simp only [List.length_cons]
          rw [show xs.length + (ys.length + 1) = xs.length + ys.length + 1 by omega,
            show xs.length + 1 + ys.length = xs.length + ys.length + 1 by omega,
            show xs.length + 1 + (ys.length + 1) = xs.length + ys.length + 2 by omega]
          simp only [pow_succ]
          ring

theorem scaled_diagonal (rho b s : ℝ) (h : 1 - s * b ≠ 0) :
    diagonal (scaledRho rho b s) (s * b) = s ^ 2 * diagonal rho b := by
  dsimp [diagonal, scaledRho]
  field_simp
  ring

theorem scaled_normalizer (rho b s : ℝ) (h : 1 - s * b ≠ 0) :
    (1 - scaledRho rho b s) * (1 - s * b) =
      1 - 2 * b * s - diagonal rho b * s ^ 2 := by
  dsimp [scaledRho]
  field_simp
  ring

theorem scalePoint_one (rho b c : ℝ) (h : b ≠ 1) :
    scalePoint rho b c 1 = (rho, b, c) := by
  have hd : 1 - b ≠ 0 := sub_ne_zero.mpr h.symm
  have hr : scaledRho rho b 1 = rho := by
    dsimp [scaledRho, diagonal]
    field_simp
    ring
  simp [scalePoint, hr]

/-- Exact finite change in the joint likelihood along the explicit curve. -/
theorem likelihood_scale {α : Type*} (R : α → α → ℝ) (x y : List α)
    (rho b c s : ℝ) (h : 1 - s * b ≠ 0) :
    pointLikelihood R x y (scalePoint rho b c s) =
      scalePolynomial (x.length + y.length) rho b
        (kernel b (diagonal rho b) c R x y) s := by
  dsimp [pointLikelihood, scalePoint, likelihood]
  rw [scaled_diagonal rho b s h, kernel_homogeneous R x y b (diagonal rho b) c s]
  rw [← mul_assoc, scaled_normalizer rho b s h]
  dsimp [scalePolynomial]
  ring

/-- Derivative of the scaling likelihood, with no inference from numerical optimization. -/
theorem scalePolynomial_derivative (N : ℕ) (rho b H : ℝ) :
    HasDerivAt (scalePolynomial N rho b H)
      (H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho)) 1 := by
  have hs := hasDerivAt_id (1 : ℝ)
  have hp := hs.pow N
  have hq := ((hasDerivAt_const (1 : ℝ) 1).sub
    (hs.const_mul (2 * b))).sub ((hs.pow 2).const_mul (diagonal rho b))
  convert (hp.const_mul H).mul hq using 1 <;>
    (try funext z) <;> simp [scalePolynomial, diagonal] <;> ring

/-- Exact scalar stationarity criterion; H can be any nonzero word likelihood factor. -/
theorem scale_stationary_iff (N : ℕ) (rho b H : ℝ) (hb : b ≠ 1) (hH : H ≠ 0) :
    H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho) = 0 ↔
      rho = calibratedRatio N := by
  have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hN : (N : ℝ) + 2 ≠ 0 := by positivity
  rw [mul_eq_zero, mul_eq_zero]
  simp only [hH, hb', or_self, false_or]
  dsimp [calibratedRatio]
  constructor
  · intro h
    apply (eq_div_iff hN).2
    nlinarith
  · intro h
    rw [h]
    field_simp
    ring

/-- A local maximum along the feasible scale direction must satisfy the source's ratio rule. -/
theorem scale_local_max_ratio (N : ℕ) (rho b H : ℝ) (hb : b ≠ 1) (hH : H ≠ 0)
    (hm : IsLocalMax (scalePolynomial N rho b H) 1) :
    rho = calibratedRatio N :=
  (scale_stationary_iff N rho b H hb hH).mp
    (hm.hasDerivAt_eq_zero (scalePolynomial_derivative N rho b H))


open Filter Set
open scoped Topology

/-- Every finite positive TKF91 indel-time point corresponds to 0<u<1. -/
theorem decay_bounds {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < decay rho b ∧ decay rho b < 1 := by
  have hb1 : b < 1 := hbr.trans hr1
  have hd : 0 < rho * (1 - b) := mul_pos hr (sub_pos.mpr hb1)
  constructor
  · exact div_pos (sub_pos.mpr hbr) hd
  · apply (div_lt_one hd).2
    nlinarith [mul_pos hb (sub_pos.mpr hr1)]

theorem survival_pos (rho b : ℝ) : 0 < survival rho b := Real.exp_pos _

theorem contrastCap_pos {rho b : ℝ} (hr : 0 < rho) (hb1 : b < 1) :
    0 < contrastCap rho b :=
  mul_pos (mul_pos hr (survival_pos rho b)) (sub_pos.mpr hb1)

/-- Inverse physical indel time: mu*t=-log(u)/(1-rho)>0. -/
theorem physical_time_pos {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < -Real.log (decay rho b) / (1 - rho) := by
  obtain ⟨hu0, hu1⟩ := decay_bounds hr hr1 hb hbr
  exact div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) (sub_pos.mpr hr1)

/-- The scaling point is continuous at the original parameter. -/
theorem scalePoint_continuous {rho b c : ℝ} (hb1 : b < 1) :
    ContinuousAt (scalePoint rho b c) 1 := by
  have hd : 1 - (1 : ℝ) * b ≠ 0 := by linarith
  unfold scalePoint scaledRho
  fun_prop

/-- Physical interior inequalities persist along the exact scaling curve. -/
theorem scalePoint_eventually_feasible {rho b c : ℝ}
    (h : Admissible rho b c) :
    ∀ᶠ s in 𝓝 (1 : ℝ), scalePoint rho b c s ∈ feasible := by
  rcases h with ⟨hr0, hr1, hb0, hbr, hc0, hcc⟩
  have hb1 : b < 1 := hbr.trans hr1
  have hne : b ≠ 1 := ne_of_lt hb1
  have hval := scalePoint_one rho b c hne
  have ht := scalePoint_continuous (rho := rho) (b := b) (c := c) hb1
  have hr : ContinuousAt (fun s => (scalePoint rho b c s).1) 1 := ht.fst
  have hb : ContinuousAt (fun s => (scalePoint rho b c s).2.1) 1 := ht.snd.fst
  have hc : ContinuousAt (fun s => (scalePoint rho b c s).2.2) 1 := ht.snd.snd
  have hu0 : 0 < decay rho b := (decay_bounds hr0 hr1 hb0 hbr).1
  have hden : rho * (1 - b) ≠ 0 := mul_ne_zero (ne_of_gt hr0) (by linarith)
  have hu : ContinuousAt
      (fun s => decay (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 := by
    dsimp [decay]
    exact (hr.sub hb).div (hr.mul (continuousAt_const.sub hb))
      (by simpa only [hval] using hden)
  have hp : ContinuousAt
      (fun s => survival (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 := by
    dsimp [survival]
    apply ContinuousAt.rexp
    exact (hu.log (by simpa only [hval] using ne_of_gt hu0)).div
      (continuousAt_const.sub hr) (by simpa only [hval] using (show 1 - rho ≠ 0 by linarith))
  have hcap : ContinuousAt
      (fun s => contrastCap (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 :=
    (hr.mul hp).mul (continuousAt_const.sub hb)
  have h1 := continuousAt_const.eventually_lt hr (by simpa only [hval] using hr0)
  have h2 := hr.eventually_lt continuousAt_const (by simpa only [hval] using hr1)
  have h3 := continuousAt_const.eventually_lt hb (by simpa only [hval] using hb0)
  have h4 := hb.eventually_lt hr (by simpa only [hval] using hbr)
  have h5 := continuousAt_const.eventually_lt hc (by simpa only [hval] using hc0)
  have h6 := hc.eventually_lt hcap (by simpa only [hval] using hcc)
  filter_upwards [h1, h2, h3, h4, h5, h6] with s h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The all-length interior theorem: the common length rule is forced at every
positive-likelihood local maximum with a free interior substitution contrast. -/
theorem interior_local_max_ratio {α : Type*} (R : α → α → ℝ) (x y : List α)
    {rho b c : ℝ} (h : Admissible rho b c)
    (hL : likelihood R x y rho b c ≠ 0)
    (hm : IsLocalMaxOn (pointLikelihood R x y) feasible (rho, b, c)) :
    rho = calibratedRatio (x.length + y.length) := by
  have hb1 : b < 1 := h.2.2.2.1.trans h.2.1
  have hbne : b ≠ 1 := ne_of_lt hb1
  have hval := scalePoint_one rho b c hbne
  have hH : kernel b (diagonal rho b) c R x y ≠ 0 := by
    intro hz
    apply hL
    simp [likelihood, hz]
  have ht : Tendsto (scalePoint rho b c) (𝓝 (1 : ℝ))
      (𝓝[feasible] (rho, b, c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [ContinuousAt, hval] using (scalePoint_continuous (rho := rho) (b := b) (c := c) hb1)
    · exact scalePoint_eventually_feasible h
  have hmc : IsLocalMax (fun s => pointLikelihood R x y (scalePoint rho b c s)) 1 := by
    change IsMaxFilter _ (𝓝 (1 : ℝ)) 1
    have hm' : IsMaxFilter (pointLikelihood R x y) (𝓝[feasible] (scalePoint rho b c 1))
        (scalePoint rho b c 1) := by simpa only [IsLocalMaxOn, hval] using hm
    exact hm'.comp_of_tendsto (by simpa only [hval] using ht)
  have hden : ∀ᶠ s in 𝓝 (1 : ℝ), 1 - s * b ≠ 0 := by
    have ht' : ContinuousAt (fun s : ℝ => 1 - s * b) 1 := by fun_prop
    exact ht'.eventually_ne (by simpa using (show 1 - b ≠ 0 by linarith))
  have heq : (fun s => pointLikelihood R x y (scalePoint rho b c s)) =ᶠ[𝓝 (1 : ℝ)]
      scalePolynomial (x.length + y.length) rho b
        (kernel b (diagonal rho b) c R x y) := by
    filter_upwards [hden] with s hs
    exact likelihood_scale R x y rho b c s hs
  apply scale_local_max_ratio (x.length + y.length) rho b _ hbne hH
  exact heq.isLocalMax_iff.mp hmc


open Filter Set
open scoped Topology

/-- The explicit positive lineage marginal reduces to the closed one-row likelihood. -/
theorem lineageSum_eq_oneRow (k : ℕ) (rho b p : ℝ) (ratios : Fin (k + 1) → ℝ)
    (hr : rho ≠ 0) :
    lineageSum k rho b p ratios = oneRow k rho b p (totalContrast k ratios) := by
  dsimp [lineageSum, oneRow, totalContrast]
  rw [pow_add]
  field_simp
  ring

/-- The sole transcendental sign in the correction is a classical strict logarithmic inequality. -/
theorem logRemainder_derivative {u : ℝ} (hu : 0 < u) :
    HasDerivAt logRemainder ((1 - u) ^ 2 / (u * (1 + u) ^ 2)) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hu1 : 1 + u ≠ 0 := by linarith
  have hi := hasDerivAt_id u
  convert (Real.hasDerivAt_log hu0).add
    (((hi.const_sub 1).const_mul 2).div (hi.const_add 1) hu1) using 1 <;>
    (try funext z) <;> simp [logRemainder] <;> field_simp <;> ring

theorem logRemainder_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    logRemainder u < 0 := by
  have hm : StrictMonoOn logRemainder (Icc u 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc u 1)
    · intro x hx
      exact (logRemainder_derivative (hu0.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hu0.trans hx.1
      rw [(logRemainder_derivative hx0).deriv]
      exact div_pos (sq_pos_of_ne_zero (by linarith [hx.2]))
        (mul_pos hx0 (sq_pos_of_ne_zero (by linarith)))
  have hh := hm (show u ∈ Icc u 1 from ⟨le_rfl, hu1.le⟩)
    (show (1 : ℝ) ∈ Icc u 1 from ⟨hu1.le, le_rfl⟩) hu1
  simpa [logRemainder] using hh

/-- The exact survival derivative when the indel coordinates change with velocity (1,v). -/
theorem survival_direction_derivative {rho b : ℝ} (hr0 : 0 < rho) (hr1 : rho < 1)
    (hb0 : 0 < b) (hbr : b < rho) (v : ℝ) :
    HasDerivAt (fun z => survival (rho + z) (b + v * z))
      (survival rho b * survivalScore rho b v) 0 := by
  have hb1 : b < 1 := hbr.trans hr1
  have hdn : rho * (1 - b) ≠ 0 := mul_ne_zero (ne_of_gt hr0) (by linarith)
  have hru : rho - b ≠ 0 := by linarith
  have hrn : rho ≠ 0 := ne_of_gt hr0
  have hbn : 1 - b ≠ 0 := by linarith
  have hr1n : 1 - rho ≠ 0 := by linarith
  have hu0 : decay rho b ≠ 0 := ne_of_gt (decay_bounds hr0 hr1 hb0 hbr).1
  have hR : HasDerivAt (fun z : ℝ => rho + z) 1 0 := (hasDerivAt_id 0).const_add rho
  have hB : HasDerivAt (fun z : ℝ => b + v * z) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add b
  have hU := (hR.sub hB).div (hR.mul (hB.const_sub 1)) (by simpa using hdn)
  have hLog := hU.log (by simpa [decay] using hu0)
  have hQuot := hLog.div (hR.const_sub 1) (by simpa using hr1n)
  convert hQuot.exp using 1 <;>
    simp [survival, survivalScore, decay] <;>
    field_simp <;> ring

/-- A reusable product-rule bridge, with the exact likelihood rather than an abstract score. -/
theorem oneRow_direction_derivative (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) (C v : ℝ) :
    HasDerivAt
      (fun z => oneRow k (rho + z) (b + v * z)
        (survival (rho + z) (b + v * z)) C)
      (oneRowScore k rho b (survival rho b) C v (survivalScore rho b v)) 0 := by
  have hR : HasDerivAt (fun z : ℝ => rho + z) 1 0 := (hasDerivAt_id 0).const_add rho
  have hB : HasDerivAt (fun z : ℝ => b + v * z) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add b
  have hP := survival_direction_derivative hr0 hr1 hb0 hbr v
  have hPow : HasDerivAt (fun z : ℝ => (b + v * z) ^ k)
      ((k : ℝ) * b ^ k * v / b) 0 := by
    cases k with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | succ k =>
        convert hB.pow (k + 1) using 1 <;> simp [pow_succ] <;>
          field_simp <;> ring
  have hOut := ((hR.const_sub 1).mul (hB.const_sub 1)).mul hPow
  have hIn := (((hR.mul (hB.const_sub 1)).const_mul ((k : ℝ) + 1)).sub
    (hB.const_mul ((k : ℝ) + 1))).add ((hB.pow 2).const_mul ((k : ℝ) + 2))
  have hExtra := (((hR.mul hP).mul (hB.const_sub 1)).const_mul C)
  convert hOut.mul (hIn.add hExtra) using 1 <;>
    (try funext z) <;> simp [oneRow, oneRowScore] <;> ring <;> simp

/-- Exact correction identity at the historical plug-in ratio. -/
theorem oneRow_score_identity (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (p C : ℝ) :
    oneRowScore k rho b p C (correctionB rho b)
        (survivalScore rho b (correctionB rho b)) =
      C * (rho * p * (1 - b) ^ 2 * b ^ k / (1 - rho)) *
        logRemainder (decay rho b) := by
  have hb1 : b < 1 := hbr.trans hr1
  have hD : 0 < 2 * rho - (rho + 1) * b := by
    nlinarith [mul_pos hr0 (sub_pos.mpr hb1)]
  have hrn : rho ≠ 0 := ne_of_gt hr0
  have hbn : b ≠ 0 := ne_of_gt hb0
  have h1b : 1 - b ≠ 0 := by linarith
  have h1r : 1 - rho ≠ 0 := by linarith
  have hrb : rho - b ≠ 0 := by linarith
  have hDn : 2 * rho - (rho + 1) * b ≠ 0 := ne_of_gt hD
  have hu : 0 < decay rho b := (decay_bounds hr0 hr1 hb0 hbr).1
  have hu1 : 1 + decay rho b ≠ 0 := by linarith
  have hk : (k : ℝ) = (4 * rho - 2) / (1 - rho) := by
    unfold calibratedRatio at hcal
    push_cast at hcal
    rw [eq_div_iff (by positivity)] at hcal
    rw [eq_div_iff h1r]
    linarith
  have hu' : 1 + decay rho b = (2 * rho - (rho + 1) * b) / (rho * (1 - b)) := by
    unfold decay
    field_simp
    ring
  unfold oneRowScore correctionB survivalScore logRemainder
  rw [hk, hu']
  unfold decay
  generalize hd : 2 * rho - (rho + 1) * b = d at hDn ⊢
  field_simp [hDn]
  rw [← hd]
  ring

/-- For every nonzero substitution contrast, the plug-in point has a nonzero
conditional likelihood score in a feasible indel direction. -/
theorem oneRow_score_ne_zero (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    oneRowScore k rho b (survival rho b) C (correctionB rho b)
      (survivalScore rho b (correctionB rho b)) ≠ 0 := by
  rw [oneRow_score_identity k hr0 hr1 hb0 hbr hcal]
  have hpos : 0 < rho * survival rho b * (1 - b) ^ 2 * b ^ k / (1 - rho) := by
    have hb1 := hbr.trans hr1
    have hp := survival_pos rho b
    positivity
  have hg : logRemainder (decay rho b) < 0 :=
    logRemainder_neg (decay_bounds hr0 hr1 hb0 hbr).1 (decay_bounds hr0 hr1 hb0 hbr).2
  exact mul_ne_zero (mul_ne_zero hC (ne_of_gt hpos)) (ne_of_lt hg)

/-- The full one-row likelihood cannot have a local maximum at a finite plug-in
fit while a nonzero substitution contrast is held fixed. -/
theorem oneRow_not_local_max (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMax
      (fun z => oneRow k (rho + z) (b + correctionB rho b * z)
        (survival (rho + z) (b + correctionB rho b * z)) C) 0 := by
  intro hm
  exact oneRow_score_ne_zero k hr0 hr1 hb0 hbr hcal hC
    (hm.hasDerivAt_eq_zero
      (oneRow_direction_derivative k hr0 hr1 hb0 hbr C (correctionB rho b)))

/-- The conditional correction curve stays in the actual physical indel domain locally. -/
theorem conditionalCurve_eventually_physical {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) :
    ∀ᶠ z in 𝓝 (0 : ℝ), conditionalCurve rho b z ∈ indelDomain := by
  have hR : ContinuousAt (fun z : ℝ => rho + z) 0 := by fun_prop
  have hB : ContinuousAt (fun z : ℝ => b + correctionB rho b * z) 0 := by fun_prop
  have h1 := continuousAt_const.eventually_lt hR (by simpa using hr0)
  have h2 := hR.eventually_lt continuousAt_const (by simpa using hr1)
  have h3 := continuousAt_const.eventually_lt hB (by simpa using hb0)
  have h4 := hB.eventually_lt hR (by simpa using hbr)
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Literal physical conditional-ML obstruction, with no unphysical directions allowed. -/
theorem oneRow_not_local_max_on (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMaxOn (conditionalLikelihood k C) indelDomain (rho, b) := by
  intro hm
  have hval : conditionalCurve rho b 0 = (rho, b) := by simp [conditionalCurve]
  have ht : Tendsto (conditionalCurve rho b) (𝓝 (0 : ℝ))
      (𝓝[indelDomain] (rho, b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (conditionalCurve rho b) 0 := by
        unfold conditionalCurve
        fun_prop
      simpa only [ContinuousAt, hval] using hc
    · exact conditionalCurve_eventually_physical hr0 hr1 hb0 hbr
  have hm' : IsMaxFilter (conditionalLikelihood k C)
      (𝓝[indelDomain] (conditionalCurve rho b 0)) (conditionalCurve rho b 0) := by
    simpa only [IsLocalMaxOn, hval] using hm
  have hc := hm'.comp_of_tendsto (by simpa only [hval] using ht)
  apply oneRow_not_local_max k hr0 hr1 hb0 hbr hcal hC
  simpa [IsLocalMax, conditionalLikelihood, conditionalCurve, Function.comp_def] using hc

/-- Empirical composition does not erase this conditional obstruction. -/
theorem empiricalContrast_formula {m h e : ℝ} (hm : m + 1 ≠ 0) (hh : h + 1 ≠ 0) :
    empiricalContrast m h e = e * (h - m) / (h + 1) := by
  dsimp [empiricalContrast, pooledFrequency]
  field_simp
  ring

theorem empiricalContrast_neg {m h e : ℝ} (hh0 : 0 ≤ h) (hhm : h < m) (he : 0 < e) :
    empiricalContrast m h e < 0 := by
  rw [empiricalContrast_formula (by linarith) (by linarith)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (sub_neg.mpr hhm)) (by linarith)

/-- The witness survival probability is exact, not a decimal approximation. -/
theorem conditional_witness_survival :
    survival (3 / 5) (11 / 35) = (3125 / 7776 : ℝ) := by
  have hu : decay (3 / 5) (11 / 35) = ((5 / 6 : ℝ) ^ 2) := by
    norm_num [decay]
  rw [survival, hu, Real.log_pow, Nat.cast_ofNat]
  rw [show (2 * Real.log (5 / 6 : ℝ)) / (1 - 3 / 5) =
      (5 : ℕ) * Real.log (5 / 6 : ℝ) by norm_num; ring]
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  norm_num

/-- A rational finite-rate witness exceeds the infinite-indel-time endpoint. -/
theorem conditional_witness_gap :
    oneRow 1 (3 / 5) (11 / 35) (3125 / 7776) (-1 / 4) -
      (1 - (3 / 5 : ℝ)) ^ 2 * (3 / 5) ^ 3 = 56311 / 13505625 := by
  norm_num [oneRow]

theorem singleton_lower {k : ℕ} (hk : 1 ≤ k) :
    (72 : ℝ)^k / 17 ≤ singletonContribution k := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (96/100 : ℝ) ^ k ≤
      Real.exp (-((16*(k : ℝ) + (16*k+1)*(16/17)) / 1000)) := by
    calc
      _ ≤ Real.exp (-4/100 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (-4/100)]) _
      _ ≤ _ := by
        rw [← Real.exp_natCast_mul]
        apply Real.exp_le_exp.mpr
        linarith
  let b : ℝ := (16/17)^16 * (99/100)^16 * (9/5)^14 * (1/4)^2
  have hb : 72 ≤ b * (96/100) := by norm_num [b]
  calc
    _ ≤ (b * (96/100))^k / 17 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb _) (by norm_num)
    _ = 1/17 * b^k * (96/100)^k := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by unfold b; positivity)

theorem shift_comparison {ι : Type*} [Fintype ι] (H : Histories ι) (k r : ℕ)
    (h : ℝ) (hp : 0 < h) (hu : h ≤ 1) :
    (h ^ 30 * (16 - 15*h)^2)^k * (1/h)^r *
      (pooledValue H - (32/15 : ℝ)^r) ≤ shiftedValue H k h := by
  have hi : 1 ≤ 1/h := (one_le_div hp).mpr hu
  rw [mul_assoc, shiftedValue]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : 0 ≤ (32/15 : ℝ)^r := by positivity
  have hw : ∑ i, H.weight i * (32/15 : ℝ)^r ≤ (32/15 : ℝ)^r := by
    rw [← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H.mass hr
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hw (pooledValue H)) (by positivity)) ?_
  rw [pooledValue, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hwi := H.nonneg i
  have hgi := H.gain_nonneg i
  rcases le_total r (H.hits i) with hge|hlt
  · calc
      _ ≤ (1/h)^r * (H.weight i * H.gain i) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hwi hr)) (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi hge) (mul_nonneg hwi hgi)
  · have hg := (H.gain_bound i).trans (pow_le_pow_right₀ (by norm_num) hlt)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hg hwi))) (by positivity)

/-- A single informative draw suffices to improve a bounded background.
All-zero hit terms have total contribution at most one. -/
theorem shift_first {ι : Type*} [Fintype ι] (H : Histories ι) (k : ℕ)
    (h : ℝ) (hp : 0 < h) (hu : h ≤ 1) :
    (h ^ 30 * (16 - 15*h)^2)^k * (1/h) *
      (pooledValue H - (1-h)) ≤ shiftedValue H k h := by
  have hi : 1 ≤ 1/h := (one_le_div hp).mpr hu
  rw [mul_assoc, shiftedValue]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hw : ∑ i, H.weight i * (1-h) ≤ 1-h := by
    rw [← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H.mass (sub_nonneg.mpr hu)
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hw (pooledValue H)) (by positivity)) ?_
  rw [pooledValue, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hw := H.nonneg i
  have hg := H.gain_nonneg i
  by_cases he : H.hits i = 0
  · have hh := H.gain_bound i
    rw [he,pow_zero] at hh
    rw [he,pow_zero,mul_one]
    field_simp
    nlinarith [mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh))]
  · calc
      _ ≤ (1/h) * (H.weight i * H.gain i) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hw (sub_nonneg.mpr hu))) (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hi he) (mul_nonneg hw hg)

private lemma shift_sup {ι Θ : Type*} [Fintype ι] (H : Θ → Histories ι)
    (P U a b : ℝ) (ha : 0 < a)
    (hP : IsLUB (Set.range (fun t => pooledValue (H t))) P)
    (h : ∀ t, a * (pooledValue (H t) - b) ≤ U) :
    a * (P - b) ≤ U := by
  rw [mul_comm, ← le_div_iff₀ ha, sub_le_iff_le_add]
  apply hP.2
  rintro _ ⟨t,rfl⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ ha, mul_comm]
  exact h t

theorem finite_profile_loss {ι Θ : Type*} [Fintype ι] (H : Θ → Histories ι)
    (P U : ℝ) (w : Θ)
    (hP : IsLUB (Set.range (fun t => pooledValue (H t))) P)
    (hw : singletonContribution 1 ≤ pooledValue (H w))
    (hU : ∀ t, shiftedValue (H t) 1 (499/500) ≤ U) :
    4 < P ∧ (2001/2000) * P ≤ U := by
  have hp := (singleton_lower (k := 1) (by norm_num)).trans (hw.trans (hP.1 ⟨w,rfl⟩))
  have hp4 : 4 < P := by linarith
  refine ⟨hp4, ?_⟩
  let h : ℝ := 499/500
  have hh := shift_sup H P U ((h^30 * (16-15*h)^2)^1 * (1/h)) (1-h)
    (by unfold h; norm_num) hP
    (fun t => (shift_first (H t) 1 h (by norm_num [h]) (by norm_num [h])).trans (hU t))
  unfold h at hh
  norm_num at hh
  linarith

theorem exponential_profile_loss {ι Θ : Type*} [Fintype ι] (H : Θ → Histories ι)
    (k : ℕ) (hk : 6 ≤ k) (P U : ℝ) (w : Θ)
    (hP : IsLUB (Set.range (fun t => pooledValue (H t))) P)
    (hw : singletonContribution k ≤ pooledValue (H w))
    (hU : ∀ t, shiftedValue (H t) k (99/100) ≤ U) :
    0 < P ∧ (101/100)^k * P ≤ U := by
  have hp := (singleton_lower (k := k) (by omega)).trans (hw.trans (hP.1 ⟨w,rfl⟩))
  have hp0 : 0 < P := lt_of_lt_of_le (by positivity) hp
  have he : (32/15 : ℝ)^(4*k) ≤ P / 40 := by
    rw [pow_mul]
    have hpow : (3 : ℝ)^6 ≤ 3^k := pow_le_pow_right₀ (by norm_num) hk
    have hstep : ((32/15 : ℝ)^4)^k * (3:ℝ)^k ≤ 72^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hcomp := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ ((32/15 : ℝ)^4)^k by positivity)
    linarith
  let h : ℝ := 99/100
  let c : ℝ := h^30 * (16-15*h)^2
  have hh := shift_sup H P U (c^k * (1/h)^(4*k)) ((32/15)^ (4*k))
    (by unfold c h; positivity) hP
    (fun t => (shift_comparison (H t) k (4*k) h (by norm_num [h]) (by norm_num [h])).trans (hU t))
  rw [pow_mul, ← mul_pow] at hh
  have h1 : (101/100 : ℝ)^k * (1007/1000)^k ≤ (c*(1/h)^4)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [c,h]) _
  have h2 : (40/39 : ℝ) ≤ (1007/1000)^k :=
    le_trans (show (40/39 : ℝ) ≤ (1007/1000)^6 by norm_num)
      (pow_le_pow_right₀ (by norm_num) hk)
  refine ⟨hp0, le_trans ?_ hh⟩
  calc
    _ = (101/100 : ℝ)^k * (40/39) * (39/40 * P) := by ring
    _ ≤ (c * (1/h)^4)^k * (39/40 * P) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1)
        (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by unfold c h; positivity)

theorem counts_shifted {ι : Type*} [Fintype ι] (F : F84Counts ι) (k : ℕ) (h : ℝ) :
    countValue F k h = shiftedValue F.history k h := by
  unfold countValue shiftedValue
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [F84Counts.history, pow_add, div_eq_mul_inv]
  ring

theorem counts_pooled {ι : Type*} [Fintype ι] (F : F84Counts ι) (k : ℕ) :
    countValue F k 1 = pooledValue F.history := by
  rw [counts_shifted]
  norm_num [shiftedValue,pooledValue]

theorem no_change_identity (k : ℕ) :
    noChangeTerm k (16/17) (1/100) (1/1000) (3/4) (15/16) =
      singletonContribution k := by
  unfold noChangeTerm singletonContribution
  rw [pow_mul,pow_mul,pow_mul,pow_mul,mul_pow,mul_pow,mul_pow]
  norm_num
  ring_nf

/-- Free optimization contains the shifted-composition fits. The constrained
value uses the fragment ratio at the pooled composition. -/
theorem fragment_profile_gap {ι Θ : Type*} [Fintype ι]
    (F : Θ → F84Counts ι) (rho r : Θ → ℝ) (k : ℕ) (P D U : ℝ) (w : Θ)
    (hP : IsLUB (Set.range (fun t => countValue (F t) k 1)) P)
    (hD : IsLUB ((fun t => countValue (F t) k 1) ''
      {t | rho t = fragmentRatio k (r t)}) D)
    (hw : noChangeTerm k (16/17) (1/100) (1/1000) (3/4) (15/16) ≤
      countValue (F w) k 1)
    (hU : ∀ t h, 0 < h → h ≤ 1 → countValue (F t) k h ≤ U) :
    D ≤ P ∧ (k = 1 → 4 < P ∧ (2001/2000) * P ≤ U) ∧
      (6 ≤ k → 0 < P ∧ (101/100)^k * P ≤ U) := by
  have hd : D ≤ P := by
    apply hD.2
    rintro _ ⟨t, _, rfl⟩
    exact hP.1 ⟨t,rfl⟩
  simp only [counts_pooled] at hP
  rw [no_change_identity, counts_pooled] at hw
  simp only [counts_shifted] at hU
  refine ⟨hd,?_,?_⟩
  · rintro rfl
    exact finite_profile_loss (fun t => (F t).history) P U w hP hw
      (fun t => hU t _ (by norm_num) (by norm_num))
  · intro hk
    exact exponential_profile_loss (fun t => (F t).history) k hk P U w hP hw
      (fun t => hU t _ (by norm_num) (by norm_num))

theorem site_expansion {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) (h : ℝ) :
    siteValue A h = countValue (siteCounts A) k h := by
  unfold siteValue countValue
  rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_add, Finset.powerset_univ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [siteCounts, termWeight, Finset.prod_mul_distrib, Finset.prod_const, pow_zero]
  ring

theorem site_lower {ι : Type*} [Fintype ι] {k : ℕ} {t : RatePoint}
    (A : Pairings ι k t) :
    noChangeTerm k t.rho t.r t.time t.g t.w ≤ siteValue A 1 := by
  unfold siteValue
  simp only [one_pow, mul_one, one_mul, div_one, show (16:ℝ)-15 = 1 by norm_num]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => A.weight i *
    ∏ j, (informativePart t (A.kind i j) * (32/15) + independentPart t (A.kind i j)))
    (fun i _ => mul_nonneg (A.nonneg i) (Finset.prod_nonneg fun j _ =>
      add_nonneg (mul_nonneg (column_bounds t _).1 (by norm_num))
        (column_bounds t _).2.1)) (Finset.mem_univ A.single))
  rw [A.probability, Fintype.prod_sum_type]
  simp only [A.matching, A.crossing, informativePart, independentPart,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have he : (t.g*(1-t.w)/2 + t.g*t.w)*(32/15) + (1-t.g) =
      (1-t.g) + t.g*(1-t.w)*(16/15) + t.g*t.w*(32/15) := by ring
  rw [he, zero_mul, zero_add]
  unfold noChangeTerm singletonMass
  exact le_of_eq (by ring)

theorem site_profile_gap {ι : Type*} [Fintype ι] (k : ℕ)
    (A : ∀ t : RatePoint, Pairings ι k t) (P D U : ℝ)
    (hP : IsLUB (Set.range (fun t => siteValue (A t) 1)) P)
    (hD : IsLUB ((fun t => siteValue (A t) 1) ''
      {t | t.rho = fragmentRatio k t.r}) D)
    (hU : ∀ t h, 0 < h → h ≤ 1 → siteValue (A t) h ≤ U) :
    D ≤ P ∧ (k = 1 → 4 < P ∧ (2001/2000) * P ≤ U) ∧
      (6 ≤ k → 0 < P ∧ (101/100)^k * P ≤ U) := by
  simp only [site_expansion] at hP hD hU
  apply fragment_profile_gap (fun t => siteCounts (A t)) RatePoint.rho RatePoint.r
    k P D U examplePoint hP hD _ hU
  rw [← site_expansion]
  exact site_lower (A examplePoint)


end IndelProfileChallenge
