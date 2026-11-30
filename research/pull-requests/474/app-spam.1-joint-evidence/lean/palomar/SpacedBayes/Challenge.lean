import Mathlib

set_option autoImplicit false

namespace SpacedBayesChallenge

/-- The finite placement parameter can be a tree edge, or an edge--length grid point. -/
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

/-- Distance-only fibres are: no hit, fraction zero, fraction one, fraction 1/2. -/
def distanceOverlap : ℚ :=
  min (9/16) (1/16) + min (81/256) (84/256) +
    min (25/256) (84/256) + min (6/256) (72/256)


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

theorem seed_factorization (s p : ℚ) (absent matches mismatches : ℕ) :
    noHit s ^ absent * hitMatch s p ^ matches *
      hitMismatch s p ^ mismatches =
    (1-s)^absent * s^(matches+mismatches) *
      p^mismatches * (1-p)^matches := by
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

end SpacedBayesChallenge
