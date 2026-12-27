import Mathlib

set_option autoImplicit false

namespace SpacedBayesChallenge

/-- The finite placement parameter can be a tree edge, or an edge and length grid point. -/
structure Model (E O : Type*) [Fintype E] [Fintype O] where
  prior : E → ℚ
  law : E → O → ℚ
  prior_nonneg : ∀ e, 0 ≤ prior e
  law_nonneg : ∀ e o, 0 ≤ law e o
  prior_normalized : (∑ e, prior e) = 1
  law_normalized : ∀ e, (∑ o, law e o) = 1

variable {E O : Type*} [Fintype E] [Fintype O]

def joint (m : Model E O) (e : E) (o : O) : ℚ := m.prior e * m.law e o

def evidence (m : Model E O) (o : O) : ℚ := ∑ e, joint m e o

def posterior (m : Model E O) (e : E) (o : O) : ℚ :=
  joint m e o / evidence m o

/-- For a two-edge model the overlap is twice the equal-prior Bayes error. -/
def overlap {X : Type*} [Fintype X] (p q : X → ℚ) : ℚ :=
  ∑ x, min (p x) (q x)

/-- One trial has no hit, a retained matching hit, or a retained mismatch. -/
def noHit (s : ℚ) : ℚ := 1 - s
def hitMatch (s p : ℚ) : ℚ := s * (1-p)
def hitMismatch (s p : ℚ) : ℚ := s * p

def sample0 : Fin 3 → ℚ := fun i =>
  if i = 0 then 3/4 else if i = 1 then 3/16 else 1/16

def sample1 : Fin 3 → ℚ := fun i =>
  if i = 0 then 1/4 else if i = 1 then 3/8 else 3/8

def pairOverlap : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    min (sample0 i * sample0 j) (sample1 i * sample1 j)

def countOverlap : ℚ :=
  min (9/16) (1/16) + min (3/8) (3/8) + min (1/16) (9/16)

/-- Distance-only fibres correspond to no hit, fraction zero, fraction one, fraction 1/2. -/
def distanceOverlap : ℚ :=
  min (9/16) (1/16) + min (81/256) (84/256) +
    min (25/256) (84/256) + min (6/256) (72/256)

def retained (A : Finset ℕ) (N : ℕ → ℕ) := ∑ x ∈ A, N x

def differences (A : Finset ℕ) (N : ℕ → ℕ) := ∑ x ∈ A, x * N x

def binMass (p : ℚ) (d x : ℕ) := (d.choose x : ℚ)*p^x*(1-p)^(d-x)

def histFactor (s p : ℚ) (d B : ℕ) (A : Finset ℕ) (M Q : ℕ) :=
  (1-s*(∑ x ∈ A, binMass p d x))^(B-M) * s^M * p^Q * (1-p)^(d*M-Q)

def smoothWeight (N b : E → ℚ) (e : E) := (N e+b e)/(∑ g, (N g+b g))

def lowerMass (H score : E → ℚ) (e : E) :=
  ∑ g ∈ Finset.univ.filter (fun g => score g ≤ score e), H g

def leaveP (H b : E → ℚ) (e : E) :=
  lowerMass H (fun g => H g+b g) e / ∑ g, H g

def queryP (N b : E → ℚ) (e : E) :=
  (1 + ∑ g ∈ Finset.univ.filter (fun g => N g+b g ≤ N e+b e+1), N g) /
    (1 + ∑ g, N g)

def heldOut [DecidableEq E] (H : E → ℚ) (e g : E) := H g - if g=e then 1 else 0

def excluded [DecidableEq E] (H b : E → ℚ) (δ : ℚ) :=
  Finset.univ.filter (fun e => queryP (heldOut H e) b e ≤ δ)

def hits (x y : Fin 3) : Fin 3 :=
  if x = 0 then (if y = 0 then 0 else 1) else (if y = 0 then 1 else 2)

def mismatches (x y : Fin 3) : Fin 3 :=
  if x = 2 then (if y = 2 then 2 else 1) else (if y = 2 then 1 else 0)

def rate (x y : Fin 3) : Fin 4 :=
  if hits x y = 0 then 0 else if mismatches x y = 0 then 1
  else if mismatches x y = hits x y then 2 else 3

def grouped {X : Type} [DecidableEq X] (f : Fin 3 → Fin 3 → X)
    (p : Fin 3 → ℚ) (z : X) : ℚ :=
  ∑ x, ∑ y, if f x y = z then p x * p y else 0

def labelMass (a : O → E) (μ : O → ℚ) (e : E) [DecidableEq E] : ℚ :=
  ∑ o ∈ Finset.univ.filter (fun o => a o = e), μ o


variable {E O : Type*} [Fintype E] [Fintype O]

theorem joint_nonneg (m : Model E O) (e : E) (o : O) :
    0 ≤ joint m e o := by
  sorry

theorem evidence_nonneg (m : Model E O) (o : O) :
    0 ≤ evidence m o := by
  sorry

theorem joint_factor (m : Model E O) (e : E) (o : O) :
    joint m e o = m.prior e * m.law e o := by
  sorry

theorem posterior_times_evidence (m : Model E O) (e : E) (o : O)
    (h : evidence m o ≠ 0) :
    posterior m e o * evidence m o = joint m e o := by
  sorry

theorem posterior_nonneg (m : Model E O) (e : E) (o : O)
    (h : 0 < evidence m o) :
    0 ≤ posterior m e o := by
  sorry

theorem posterior_normalized (m : Model E O) (o : O)
    (h : evidence m o ≠ 0) :
    (∑ e, posterior m e o) = 1 := by
  sorry

theorem full_joint_normalized (m : Model E O) :
    (∑ o, evidence m o) = 1 := by
  sorry

theorem posterior_fibre_calibration (m : Model E O) (e : E) (r : ℚ)
    (s : Finset O) (h : ∀ o ∈ s, evidence m o ≠ 0 ∧ posterior m e o = r) :
    (∑ o ∈ s, joint m e o) = r * (∑ o ∈ s, evidence m o) := by
  sorry

theorem credible_miss_bound (mass delta : ℚ)
    (h : 1 - delta ≤ mass) : 1 - mass ≤ delta := by
  sorry

theorem sum_min_le_min_sums {X : Type*} (s : Finset X) (f g : X → ℚ) :
    (∑ x ∈ s, min (f x) (g x)) ≤
      min (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  sorry

theorem min_add_bound (a b c d : ℚ) :
    min a b + min c d ≤ min (a+c) (b+d) := by
  sorry

theorem seed_three_outcomes_normalized (s p : ℚ) :
    noHit s + hitMatch s p + hitMismatch s p = 1 := by
  sorry

theorem seed_three_outcomes_nonneg (s p : ℚ)
    (hs : 0 ≤ s ∧ s ≤ 1) (hp : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ noHit s ∧ 0 ≤ hitMatch s p ∧ 0 ≤ hitMismatch s p := by
  sorry

theorem seed_factorization (s p : ℚ) (absent matchingSites mismatches : ℕ) :
    noHit s ^ absent * hitMatch s p ^ matchingSites *
      hitMismatch s p ^ mismatches =
    (1-s)^absent * s^(matchingSites+mismatches) *
      p^mismatches * (1-p)^matchingSites := by
  sorry

theorem witness_single_law0 :
    sample0 0 = 3/4 ∧ sample0 1 = 3/16 ∧ sample0 2 = 1/16 := by
  sorry

theorem witness_single_law1 :
    sample1 0 = 1/4 ∧ sample1 1 = 3/8 ∧ sample1 2 = 3/8 := by
  sorry

theorem witness_pair_overlap : pairOverlap = 13/32 := by
  sorry

theorem witness_count_overlap : countOverlap = 1/2 := by
  sorry

theorem witness_distance_overlap : distanceOverlap = 1/2 := by
  sorry

theorem witness_strict_improvement :
    pairOverlap / 2 < countOverlap / 2 ∧
      pairOverlap / 2 < distanceOverlap / 2 := by
  sorry

theorem selected_zero_ambiguity :
    (1/5 : ℚ) * (1 - 1/4) = (3/10) * (1 - 1/2) := by
  sorry

theorem identity_categories_distinguish :
    ((1/2 : ℚ) * (1/2)) / ((1/2)*(1/2)+(1/2)*(1/4)) = 2/3 ∧
    ((1/2 : ℚ) * (1/4)) / ((1/2)*(1/4)+(1/2)*(1/2)) = 1/3 := by
  sorry

theorem independent_double_count_counterexample :
    (1/2 : ℚ) ≠ (1/2)*(3/4) := by
  sorry

theorem histogram_factorization (s p : ℚ) (d B : ℕ) (A : Finset ℕ) (N : ℕ → ℕ)
    (ha : ∀ x ∈ A, x ≤ d) :
    (1-s*(∑ x ∈ A, binMass p d x))^(B-retained A N) *
      (∏ x ∈ A, (s * binMass p d x)^(N x)) =
    (∏ x ∈ A, (d.choose x : ℚ)^(N x)) *
      histFactor s p d B A (retained A N) (differences A N) := by
  sorry

theorem credible_coverage (m : Model E O) (C : O → Finset E) (δ : ℚ)
    (hc : ∀ o, 0 < evidence m o → 1-δ ≤ ∑ e ∈ C o, posterior m e o) :
    1-δ ≤ ∑ o, ∑ e ∈ C o, joint m e o := by
  sorry

theorem decision_fibre {A B : Type*} (J : A → B → ℚ) (F : Finset B) (a : A) (pick : B → A)
    (h : ∀ o ∈ F, ∀ e, J e o ≤ J (pick o) o) :
    (∑ o ∈ F, J a o) ≤ ∑ o ∈ F, J (pick o) o ∧
    ((∑ o ∈ F, J a o) = ∑ o ∈ F, J (pick o) o ↔ ∀ o ∈ F, ∀ e, J e o ≤ J a o) := by
  sorry

theorem smoothing_normalized (N b : E → ℚ) (hp : 0 < ∑ g, (N g+b g)) :
    (∑ e, smoothWeight N b e) = 1 := by
  sorry

theorem smoothing_error (P U : E → ℚ) (hu : ∀ e, 0 ≤ U e) (hp : 0 < ∑ e, U e) :
    (∑ e, |P e - (∑ g, P g)*(U e / ∑ g, U g)|) ≤ 2 * ∑ e, |P e - U e| := by
  sorry

theorem rank_identity [DecidableEq E] (H b : E → ℚ) (e : E) :
    queryP (heldOut H e) b e = leaveP H b e := by
  sorry

theorem rank_coverage [DecidableEq E] (H b : E → ℚ) (δ : ℚ)
    (hu : ∀ e, 0 ≤ H e) (hs : 0 < ∑ e, H e) (hd : 0 ≤ δ) :
    (∑ e ∈ excluded H b δ, H e) ≤ δ * ∑ e, H e := by
  sorry

theorem rule_excess (P U : E → O → ℚ) (a pick : O → E)
    (hu : ∀ o e, U e o ≤ U (pick o) o) :
    (∑ o, P (a o) o) - (∑ o, P (pick o) o) ≤ ∑ o, ∑ e, |P e o - U e o| := by
  sorry

theorem set_coverage_error (m : Model E O) (w : E → O → ℚ) (C : O → Finset E) (δ : ℚ)
    (hc : ∀ o, 1-δ ≤ ∑ e ∈ C o, w e o) :
    1-δ - (∑ o, ∑ e, |joint m e o - evidence m o * w e o|) ≤
      ∑ o, ∑ e ∈ C o, joint m e o := by
  sorry

theorem prefix_minimal (w : E → ℚ) (τ target : ℚ) (ht : 0 ≤ τ) (k : ℕ)
    (h : (k:ℚ)*τ + (∑ e, max (w e-τ) 0) < target)
    (D : Finset E) (hd : D.card ≤ k) : (∑ e ∈ D, w e) < target := by
  sorry

theorem witness_counts : overlap (grouped hits sample0) (grouped hits sample1) =
    countOverlap := by
  sorry

theorem witness_rates : overlap (grouped rate sample0) (grouped rate sample1) =
    distanceOverlap := by
  sorry

theorem witness_combined :
    overlap (grouped (fun x y => (hits x y, mismatches x y)) sample0)
      (grouped (fun x y => (hits x y, mismatches x y)) sample1) = pairOverlap := by
  sorry

theorem exchangeable_coverage [DecidableEq E] (a : O → E) (μ : O → ℚ) (H b : E → ℚ)
    (δ : ℚ) (hu : ∀ e, 0 ≤ H e) (hs : 0 < ∑ e, H e) (hd : 0 ≤ δ)
    (hm : ∀ e, labelMass a μ e = H e / (∑ g, H g)) :
    (∑ o ∈ Finset.univ.filter (fun o => queryP (heldOut H (a o)) b (a o) ≤ δ), μ o) ≤ δ := by
  sorry

theorem exchangeable_labels [DecidableEq E] {I : Type*} [Fintype I]
    (a : I → O → E) (i : I) (μ : O → ℚ) (H : E → ℚ)
    (norm : ∑ o, μ o = 1) (size : ∑ e, H e = (Fintype.card I : ℚ))
    (counts : ∀ o e, (∑ j, if a j o = e then (1:ℚ) else 0) = H e)
    (symm : ∀ j e, labelMass (a j) μ e = labelMass (a i) μ e) (e : E) :
    labelMass (a i) μ e = H e / (∑ g, H g) := by
  sorry

end SpacedBayesChallenge
