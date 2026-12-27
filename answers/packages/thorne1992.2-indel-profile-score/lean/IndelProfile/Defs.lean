import Mathlib

noncomputable section

/-!
TKF91 recurrences and TKF92 composition profiles.
The signed recurrence is the TKF91 word likelihood after
factoring out the observed residue frequencies. Individual signed paths need not
have nonnegative weights.
-/
namespace IndelProfile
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

end IndelProfile
