module

public import Mathlib

/-! Independent Palomar challenge. The only intended proof holes in this
package occur below. No project proof module is imported. -/

@[expose] public section

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ConcatenationNNI

inductive Tree where
  | tip
  | join (left right : Tree)
  deriving DecidableEq, Repr

def leaves : Tree → ℕ
  | .tip => 1
  | .join L R => leaves L + leaves R

inductive State where
  | zero
  | one
  | both
  deriving DecidableEq, Repr

def mergeState : State → State → State
  | .zero, .one => .both
  | .one, .zero => .both
  | .both, s => s
  | s, .both => s
  | s, _ => s

def increment : State → State → ℕ
  | .zero, .one => 1
  | .one, .zero => 1
  | _, _ => 0

structure Summary where
  state : State
  cost : ℕ
  deriving DecidableEq, Repr

def mergeSummary (x y : Summary) : Summary :=
  ⟨mergeState x.state y.state, x.cost + y.cost + increment x.state y.state⟩

abbrev Sample := Summary × ℝ

def blend (x y : Sample) : Sample :=
  (mergeSummary x.1 y.1, x.2 * y.2)

/-- Exhaustive independent leaf assignments. `p` is the weight of 1 and `q` the weight of 0.
At `q=1-p`, for `p∈[0,1]`, these are the exact Bernoulli probabilities of all characters. -/
def data : Tree → ℝ → ℝ → List Sample
  | .tip, p, q => [(⟨.zero, 0⟩, q), (⟨.one, 0⟩, p)]
  | .join L R, p, q =>
      (data L p q).flatMap fun x => (data R p q).map (blend x)

structure Stats where
  a : ℝ
  b : ℝ
  c : ℝ
  mean : ℝ
  deriving Repr

def statsZero : Stats := ⟨0, 0, 0, 0⟩

def statsAdd (s t : Stats) : Stats :=
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.mean + t.mean⟩

def mass (s : Stats) : ℝ := s.a + s.b + s.c

def atom (x : Sample) : Stats :=
  ⟨if x.1.state = .zero then x.2 else 0,
   if x.1.state = .one then x.2 else 0,
   if x.1.state = .both then x.2 else 0,
   (x.1.cost : ℝ) * x.2⟩

def sumStats : List Sample → Stats
  | [] => statsZero
  | x :: xs => statsAdd (atom x) (sumStats xs)

/-- The mean formula retains mass factors, so the recurrence also works for unnormalized
weights and makes no independence assumption between a subtree's root state and its cost. -/
def mergeStats (s t : Stats) : Stats :=
  ⟨s.a * t.a + s.a * t.c + s.c * t.a,
   s.b * t.b + s.b * t.c + s.c * t.b,
   s.a * t.b + s.b * t.a + s.c * t.c,
   s.mean * mass t + mass s * t.mean + s.a * t.b + s.b * t.a⟩

def stats : Tree → ℝ → ℝ → Stats
  | .tip, p, q => ⟨q, p, 0, 0⟩
  | .join L R, p, q => mergeStats (stats L p q) (stats R p q)

/-- `A,B` remove the forced factors `q,p` from the singleton probabilities. -/
structure Profile where
  A : ℝ
  B : ℝ
  C : ℝ

def profile : Tree → ℝ → ℝ → Profile
  | .tip, _, _ => ⟨1, 1, 0⟩
  | .join L R, p, q =>
      let x := profile L p q
      let y := profile R p q
      ⟨q * x.A * y.A + x.A * y.C + x.C * y.A,
       p * x.B * y.B + x.B * y.C + x.C * y.B,
       p * q * (x.A * y.B + x.B * y.A) + x.C * y.C⟩

def AB_CD (A B C D : Tree) : Tree := .join (.join A B) (.join C D)

def AC_BD (A B C D : Tree) : Tree := .join (.join A C) (.join B D)

def better (C D : Tree) : Tree := AB_CD .tip .tip C D

def worse (C D : Tree) : Tree := AC_BD .tip .tip C D

/-- Difference in exact Bernoulli expected Fitch scores, worse minus better. -/
def bernoulliGap (C D : Tree) (p : ℝ) : ℝ :=
  (sumStats (data (worse C D) p (1-p))).mean -
  (sumStats (data (better C D) p (1-p))).mean

def gapDensity (C D : Tree) (p : ℝ) : ℝ :=
  p * (1-p) / 2 *
    ((profile C p (1-p)).A - (profile C p (1-p)).B) *
    ((profile D p (1-p)).A - (profile D p (1-p)).B)

/-- The first-order Ewens gap, represented by its beta integral. The connection with the
coalescent's Ewens sampling formula is cited background, not an axiom of this project. -/
def firstOrderGap (C D : Tree) : ℝ := ∫ p in (0 : ℝ)..1, gapDensity C D p

def comb : ℕ → Tree
  | 0 => .tip
  | k+1 => .join .tip (comb k)

end ConcatenationNNI
-- END SHARED DEFINITIONS

namespace ConcatenationNNIChallenge
open ConcatenationNNI

/-- Lemma 2.1. -/
theorem stats_eq_enumeration (T : Tree) (p q : ℝ) :
    stats T p q = sumStats (data T p q) := by
  sorry

/-- Lemma 2.1. -/
theorem stats_mass (T : Tree) (p q : ℝ) :
    mass (stats T p q) = (p+q) ^ leaves T := by
  sorry

/-- Lemma 2.1. -/
theorem bernoulli_mass (T : Tree) (p : ℝ) :
    mass (sumStats (data T p (1-p))) = 1 := by
  sorry

/-- Lemma 2.2. -/
theorem nni_stats_identity (A B C D : Stats) :
    (mergeStats (mergeStats A C) (mergeStats B D)).mean -
      (mergeStats (mergeStats A B) (mergeStats C D)).mean =
    (A.a * D.b - A.b * D.a) * (B.a * C.b - B.b * C.a) := by
  sorry

/-- Lemma 2.2. -/
theorem nni_enumeration_identity (A B C D : Tree) (p q : ℝ) :
    (sumStats (data (AC_BD A B C D) p q)).mean -
      (sumStats (data (AB_CD A B C D) p q)).mean =
    ((stats A p q).a * (stats D p q).b - (stats A p q).b * (stats D p q).a) *
      ((stats B p q).a * (stats C p q).b - (stats B p q).b * (stats C p q).a) := by
  sorry

/-- Section 3 definitions. -/
theorem profile_matches_stats (T : Tree) (p q : ℝ) :
    (stats T p q).a = q * (profile T p q).A ∧
    (stats T p q).b = p * (profile T p q).B ∧
    (stats T p q).c = (profile T p q).C := by
  sorry

/-- Theorem 3.1. -/
theorem bernoulli_gap_factorization (C D : Tree) (p : ℝ) :
    bernoulliGap C D p = p^2 * (1-p)^2 *
      ((profile C p (1-p)).A - (profile C p (1-p)).B) *
      ((profile D p (1-p)).A - (profile D p (1-p)).B) := by
  sorry

/-- Theorem 3.1. -/
theorem bernoulli_gap_positive (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hhalf : p ≠ 1/2) :
    0 < bernoulliGap C D p := by
  sorry

/-- Theorem 3.1. -/
theorem bernoulli_gap_half (C D : Tree) : bernoulliGap C D (1/2) = 0 := by
  sorry

/-- Lemma 3.2. -/
theorem profile_nonneg (T : Tree) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ (profile T p q).A ∧ 0 ≤ (profile T p q).B ∧ 0 ≤ (profile T p q).C := by
  sorry

/-- Lemma 3.2. -/
theorem profile_singletons_pos (T : Tree) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (profile T p q).A ∧ 0 < (profile T p q).B := by
  sorry

/-- Lemma 3.2. -/
theorem profile_order (T : Tree) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ q) :
    (profile T p q).B ≤ (profile T p q).A := by
  sorry

/-- Lemma 3.2. -/
theorem profile_order_strict (T : Tree) (hT : T ≠ .tip) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p < q) :
    (profile T p q).B < (profile T p q).A := by
  sorry

/-- Lemma 3.2. -/
theorem profile_swap (T : Tree) (p q : ℝ) :
    (profile T q p).A = (profile T p q).B ∧
    (profile T q p).B = (profile T p q).A ∧
    (profile T q p).C = (profile T p q).C := by
  sorry

/-- Theorem 4.1. -/
theorem gapDensity_nonneg (C D : Tree) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ gapDensity C D p := by
  sorry

/-- Theorem 4.1. -/
theorem firstOrderGap_as_expectation (C D : Tree) :
    firstOrderGap C D = ∫ p in (0 : ℝ)..1, bernoulliGap C D p / (2*p*(1-p)) := by
  sorry

/-- Theorem 4.1. -/
theorem firstOrderGap_pos (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip) :
    0 < firstOrderGap C D := by
  sorry

/-- Theorem 4.1. -/
theorem firstOrderGap_pos_iff (C D : Tree) :
    0 < firstOrderGap C D ↔ C ≠ .tip ∧ D ≠ .tip := by
  sorry

/-- Corollary 4.2. -/
theorem all_taxon_certificate {n : ℕ} (hn : 6 ≤ n) :
    ∃ C D : Tree, leaves (worse C D) = n ∧ leaves (better C D) = n ∧
      0 < firstOrderGap C D := by
  sorry

/-- Lemma 4.3. -/
theorem profile_normalized (T : Tree) {p q : ℝ} (hpq : p + q = 1) :
    q * (profile T p q).A + p * (profile T p q).B + (profile T p q).C = 1 := by
  sorry

/-- Lemma 4.3. -/
theorem profile_excess_nonneg (T : Tree) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (horder : p ≤ q) :
    0 ≤ 2 * p * q * ((profile T p q).A - (profile T p q).B) -
      (q - p) * (profile T p q).C := by
  sorry

/-- Lemma 4.3. -/
theorem profile_difference_lower (T : Tree) (hT : T ≠ .tip) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (horder : p ≤ q) :
    q - p ≤ (profile T p q).A - (profile T p q).B := by
  sorry

/-- Theorem 4.4(a). -/
theorem gapDensity_uniform_lower (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * (1 - p) / 2 * (1 - 2 * p)^2 ≤ gapDensity C D p := by
  sorry

/-- Theorem 4.4 proof. -/
theorem baseline_integral :
    (∫ p in (0 : ℝ)..1, p * (1-p) / 2 * (1-2*p)^2) = 1/60 := by
  sorry

/-- Theorem 4.4(b). -/
theorem firstOrderGap_ge_one_sixtieth (C D : Tree) (hC : C ≠ .tip) (hD : D ≠ .tip) :
    (1 : ℝ) / 60 ≤ firstOrderGap C D := by
  sorry

/-- Theorem 4.4(b), sharpness. -/
theorem cherries_firstOrderGap :
    firstOrderGap (.join .tip .tip) (.join .tip .tip) = (1 : ℝ) / 60 := by
  sorry

/-- Theorem 4.4(c). -/
theorem all_taxon_uniform_certificate {n : ℕ} (hn : 6 ≤ n) :
    ∃ C D : Tree, leaves (worse C D) = n ∧ leaves (better C D) = n ∧
      (1 : ℝ)/60 ≤ firstOrderGap C D := by
  sorry

/-- Lemma 5.1. -/
theorem same_trial_separation (n r c PZ PY nu LZ LY : ℝ)
    (hc : 0 < c) (hr : 1 < r) (hPZ : 0 < PZ) (hq : PZ/c < 1)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c)) :
    -(PZ-PY)*Real.log (PZ/((r-1)*c)) + 2*n*Real.log (1-PZ/c) -
      nu*n*Real.log r ≤ LZ-LY := by
  sorry

/-- Theorem 5.2. -/
theorem likelihood_gap_lower_bound
    (n r c PZ PY nu LZ LY theta g M V : ℝ)
    (hn : 0 ≤ n) (hr : 2 ≤ r) (hc : 1/2 ≤ c)
    (htheta : 0 < theta) (hg : 0 < g) (hM : 0 < M) (hV : 0 ≤ V)
    (hPZ : 0 < PZ) (hscore : PZ ≤ M*theta)
    (hgap : g*theta ≤ PZ-PY) (hnu : nu ≤ V*theta)
    (hsmall : 2*M*theta ≤ 1/2)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c)) :
    theta * (g*Real.log (1/(2*M*theta)) - 8*n*M - V*n*Real.log r) ≤ LZ-LY := by
  sorry

/-- Theorem 5.2, strict form. -/
theorem strict_likelihood_from_bounds
    (n r c PZ PY nu LZ LY theta g M V : ℝ)
    (hn : 0 ≤ n) (hr : 2 ≤ r) (hc : 1/2 ≤ c)
    (htheta : 0 < theta) (hg : 0 < g) (hM : 0 < M) (hV : 0 ≤ V)
    (hPZ : 0 < PZ) (hscore : PZ ≤ M*theta)
    (hgap : g*theta ≤ PZ-PY) (hnu : nu ≤ V*theta)
    (hsmall : 2*M*theta ≤ 1/2)
    (hlo : -PZ * Real.log (PZ / ((r-1)*c)) - nu*n*Real.log r ≤ LZ)
    (hup : LY ≤ -PY * Real.log ((PZ/c)/(r-1)) - 2*n*Real.log (1-PZ/c))
    (hthreshold : 8*n*M + V*n*Real.log r < g*Real.log (1/(2*M*theta))) :
    LY < LZ := by
  sorry

end ConcatenationNNIChallenge
