import Mathlib

/-! Independent Palomar environment. -/
open scoped Classical

namespace AlloppPriorChallenge

-- BEGIN SHARED DEFINITIONS
/-! Definitions for the finite ancestral allopolyploid prior. -/
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-- Types of backwards events. An index chooses an unordered active pair or one active lineage. -/
inductive Event where
  | diploid (index : ℕ)
  | tetraploid (index : ℕ)
  | hybrid (index : ℕ)
  deriving DecidableEq, Repr

/-- An index is in the lexicographic list of unordered pairs, or in the active T list. -/
def legal (d t : ℕ) : Event → Prop
  | .diploid i => i < d.choose 2
  | .tetraploid i => i < t.choose 2
  | .hybrid i => i < t

def nextD (d : ℕ) : Event → ℕ
  | .diploid _ => d - 1
  | .tetraploid _ => d
  | .hybrid _ => d + 2

def nextT (t : ℕ) : Event → ℕ
  | .diploid _ => t
  | .tetraploid _ => t - 1
  | .hybrid _ => t - 1

/-- Complete finite event histories, without waiting times. -/
inductive ValidHistory : ℕ → ℕ → List Event → Prop where
  | stop : ValidHistory 1 0 []
  | step {d t : ℕ} {e : Event} {es : List Event} :
      1 ≤ d → legal d t e →
      ValidHistory (nextD d e) (nextT t e) es → ValidHistory d t (e :: es)

def hybridCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .hybrid _ => true | _ => false).length

def diploidCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .diploid _ => true | _ => false).length

def tetraploidCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .tetraploid _ => true | _ => false).length

/-- The three unscaled per-choice rates are a, 2, and theta. -/
def totalRate (a theta : ℝ) (d t : ℕ) : ℝ :=
  a * (d.choose 2 : ℝ) + 2 * (t.choose 2 : ℝ) + theta * t

def eventRate (a theta : ℝ) : Event → ℝ
  | .diploid _ => a
  | .tetraploid _ => 2
  | .hybrid _ => theta

noncomputable def stepPGF (a theta z : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, d, t => if d = 1 ∧ t = 0 then 1 else 0
  | k + 1, d, t =>
      if d = 1 ∧ t = 0 then 1 else
      (∑ _i ∈ Finset.range (d.choose 2),
         a / totalRate a theta d t * stepPGF a theta z k (d - 1) t) +
      (∑ _i ∈ Finset.range (t.choose 2),
         2 / totalRate a theta d t * stepPGF a theta z k d (t - 1)) +
      (∑ _i ∈ Finset.range t,
         theta / totalRate a theta d t * z * stepPGF a theta z k (d + 2) (t - 1))

/-- Hybrid count PGF, including the empty-T case. -/
noncomputable def countPGF (theta z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + theta * z) / ((n : ℝ) + theta) * countPGF theta z n

/-- Explicit finite enumeration of indexed chronological histories. -/
def histories : ℕ → ℕ → ℕ → List (List Event)
  | 0, d, t => if d = 1 ∧ t = 0 then [[]] else []
  | k + 1, d, t => if d = 1 ∧ t = 0 then [[]] else
      ((List.range (d.choose 2)).flatMap (fun i =>
        (histories k (d - 1) t).map (fun es => Event.diploid i :: es)) ++
      (List.range (t.choose 2)).flatMap (fun i =>
        (histories k d (t - 1)).map (fun es => Event.tetraploid i :: es))) ++
      (List.range t).flatMap (fun i =>
        (histories k (d + 2) (t - 1)).map (fun es => Event.hybrid i :: es))

/-- Product of actual indexed jump weights, with one z per hybrid. -/
noncomputable def pathFactor (a theta z : ℝ) : ℕ → ℕ → List Event → ℝ
  | _, _, [] => 1
  | d, t, e :: es =>
      (eventRate a theta e / totalRate a theta d t) *
      (match e with | .hybrid _ => z | _ => 1) *
      pathFactor a theta z (nextD d e) (nextT t e) es

noncomputable def pathCountWeight (a theta : ℝ) (d t h : ℕ) (es : List Event) : ℝ :=
  if hybridCount es = h then pathFactor a theta 1 d t es else 0

/-- Every event gets its actual state-dependent exponential clock. -/
def pathClocks (scale a theta : ℝ) : ℕ → ℕ → List Event → List ℝ
  | _, _, [] => []
  | d, t, e :: es => scale * totalRate a theta d t ::
      pathClocks scale a theta (nextD d e) (nextT t e) es

/-- The displayed continuous density on one indexed history and its gap coordinates. -/
noncomputable def pathDensity (scale a theta : ℝ) : ℕ → ℕ → List Event → List ℝ → ℝ
  | _, _, [], [] => 1
  | d, t, e :: es, x :: xs =>
      scale * eventRate a theta e * Real.exp (-(scale * totalRate a theta d t * x)) *
        pathDensity scale a theta (nextD d e) (nextT t e) es xs
  | _, _, _, _ => 0

/-- Exact count law, a triangular recurrence using O(t^2) arithmetic. -/
noncomputable def countMass (theta : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, h + 1 =>
      ((n : ℝ) * countMass theta n (h + 1) + theta * countMass theta n h) /
        ((n : ℝ) + theta)

def rising (theta : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + theta) * rising theta n

/-- Count-specific sum over every finite indexed history (zero if more events than fuel). -/
noncomputable def stepMass (a theta : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, d, t, h => if d = 1 ∧ t = 0 ∧ h = 0 then 1 else 0
  | k + 1, d, t, h =>
      if d = 1 ∧ t = 0 then (if h = 0 then 1 else 0) else
      (∑ _i ∈ Finset.range (d.choose 2),
         a / totalRate a theta d t * stepMass a theta k (d - 1) t h) +
      (∑ _i ∈ Finset.range (t.choose 2),
         2 / totalRate a theta d t * stepMass a theta k d (t - 1) h) +
      (∑ _i ∈ Finset.range t,
         theta / totalRate a theta d t *
           if h = 0 then 0 else stepMass a theta k (d + 2) (t - 1) (h - 1))

/-- Integrated product of the actual exponential waiting densities. -/
noncomputable def clockIntegral : List ℝ → ℝ≥0∞
  | [] => 1
  | q :: qs => ∫⁻ x : ℝ, exponentialPDF q x * clockIntegral qs

/-- Conditional jump probability times the normalized waiting density. -/
noncomputable def eventDensity (q c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c / q) * exponentialPDF q x

def orientPair {A : Type*} (p : A × A) (b : Bool) : A × A :=
  if b then (p.2, p.1) else p

/-- Every asymmetric donor-parent pair has one independently observable orientation bit. -/
abbrev OrientationIndex {I : Type*} (p : I → ℕ × ℕ) := {i : I // (p i).1 ≠ (p i).2}

noncomputable def markingVector {I : Type*} (p : I → ℕ × ℕ)
    (b : OrientationIndex p → Bool) (i : I) : ℕ × ℕ :=
  if hi : (p i).1 ≠ (p i).2 then orientPair (p i) (b ⟨i, hi⟩) else p i

/-- Reassign desired hybrid-count mass while retaining the conditional network law. -/
noncomputable def retarget {A B : Type*} (w : A → ℝ) (key : A → B) (old target : B → ℝ) (x : A) : ℝ :=
  w x * target (key x) / old (key x)

noncomputable def fibreMass {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (b : B) : ℝ := ∑ a, if key a = b then w a else 0
-- END SHARED DEFINITIONS

theorem potential_decreases {d t : ℕ} {e : Event} (hd : 1 ≤ d) (he : legal d t e) :
    nextD d e + 3 * nextT t e < d + 3 * t := by
  sorry

theorem history_counts {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    diploidCount es + 1 = d + 2 * hybridCount es ∧
    tetraploidCount es + hybridCount es = t ∧
    es.length = diploidCount es + tetraploidCount es + hybridCount es := by
  sorry

theorem history_dimension {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    es.length + 1 = d + t + 2 * hybridCount es ∧ es.length + 1 ≤ d + 3 * t := by
  sorry

theorem totalRate_pos {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    0 < totalRate a theta d t := by
  sorry

theorem outgoing_mass {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    (∑ _i ∈ Finset.range (d.choose 2), a / totalRate a theta d t) +
    (∑ _i ∈ Finset.range (t.choose 2), 2 / totalRate a theta d t) +
    (∑ _i ∈ Finset.range t, theta / totalRate a theta d t) = 1 := by
  sorry

theorem clock_normalized (qs : List ℝ) (hqs : ∀ q ∈ qs, 0 < q) : clockIntegral qs = 1 := by
  sorry

theorem event_density_integral {q c : ℝ} (hq : 0 < q) :
    (∫⁻ x : ℝ, eventDensity q c x) = ENNReal.ofReal (c / q) := by
  sorry

theorem event_density_formula {q c x : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    eventDensity q c x = ENNReal.ofReal (c * Real.exp (-(q * x))) := by
  sorry

theorem path_density_positive {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (d t : ℕ) (es : List Event) (xs : List ℝ) (hlen : es.length = xs.length) :
    0 < pathDensity scale a theta d t es xs := by
  sorry

theorem all_histories_pgf {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (z : ℝ) (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta z fuel d t = countPGF theta z t := by
  sorry

theorem history_normalized {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta 1 fuel d t = 1 := by
  sorry

theorem hybrid_pgf_product (theta z : ℝ) (t : ℕ) :
    countPGF theta z t = ∏ i ∈ Finset.range t, ((i : ℝ) + theta * z) / ((i : ℝ) + theta) := by
  sorry

theorem rising_pos {theta : ℝ} (htheta : 0 < theta) (n : ℕ) : 0 < rising theta n := by
  sorry

theorem countMass_stirling {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    countMass theta n h = (Nat.stirlingFirst n h : ℝ) * theta ^ h / rising theta n := by
  sorry

theorem all_histories_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h = countMass theta t h := by
  sorry

theorem countMass_nonneg {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    0 ≤ countMass theta n h := by
  sorry

theorem countMass_pos {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : 1 ≤ h) (hhn : h ≤ n) : 0 < countMass theta n h := by
  sorry

theorem countMass_eq_zero_of_gt {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : n < h) : countMass theta n h = 0 := by
  sorry

theorem countMass_empty (theta : ℝ) : countMass theta 0 0 = 1 := by
  sorry

theorem exact_hybrid_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h =
      (Nat.stirlingFirst t h : ℝ) * theta ^ h / rising theta t := by
  sorry

theorem history_sum_eq_stepPGF (a theta z : ℝ) (fuel d t : ℕ) :
    ((histories fuel d t).map (pathFactor a theta z d t)).sum = stepPGF a theta z fuel d t := by
  sorry

theorem history_sum_eq_stepMass (a theta : ℝ) (fuel d t h : ℕ) :
    ((histories fuel d t).map (pathCountWeight a theta d t h)).sum =
      stepMass a theta fuel d t h := by
  sorry

theorem histories_nodup (fuel d t : ℕ) : (histories fuel d t).Nodup := by
  sorry

theorem enumerated_valid (fuel d t : ℕ) (hd : 1 ≤ d) (es : List Event)
    (he : es ∈ histories fuel d t) : ValidHistory d t es := by
  sorry

theorem valid_enumerated {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    (fuel : ℕ) (hlen : es.length ≤ fuel) : es ∈ histories fuel d t := by
  sorry

theorem history_clocks_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {scale a theta : ℝ} (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta) :
    ∀ q ∈ pathClocks scale a theta d t es, 0 < q := by
  sorry

theorem history_weight_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta) :
    0 < pathFactor a theta 1 d t es := by
  sorry

theorem continuous_history_normalized {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathFactor a theta 1 d t es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum = 1 := by
  sorry

theorem continuous_count_mass {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathCountWeight a theta d t h es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum =
      countMass theta t h := by
  sorry

theorem retarget_history_class {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1)
    (target : ℝ) (hp : countMass theta t h ≠ 0) :
    ((histories fuel d t).map fun es =>
      (target / countMass theta t h) * pathCountWeight a theta d t h es).sum = target := by
  sorry

theorem orientPair_injective {A : Type*} (p : A × A) (hp : p.1 ≠ p.2) :
    Function.Injective (orientPair p) := by
  sorry

theorem markingVector_injective {I : Type*} (p : I → ℕ × ℕ) :
    Function.Injective (markingVector p) := by
  sorry

theorem markingVector_complete {I : Type*} (p v : I → ℕ × ℕ)
    (hv : ∀ i, v i = p i ∨ v i = ((p i).2, (p i).1)) :
    ∃ b : OrientationIndex p → Bool, markingVector p b = v := by
  sorry

theorem distinct_markings {I : Type*} [Fintype I] (p : I → ℕ × ℕ) :
    (Finset.univ.image (markingVector p)).card = 2 ^ Fintype.card (OrientationIndex p) := by
  sorry

theorem quotient_density {I : Type*} [Fintype I] (p : I → ℕ × ℕ) (density : ℝ) :
    (∑ _b : OrientationIndex p → Bool, density) =
      (2 : ℝ) ^ Fintype.card (OrientationIndex p) * density := by
  sorry

theorem orientPair_temporal {A : Type*} [LinearOrder A] (p : A × A) (b : Bool) (h : A) :
    (h < (orientPair p b).1 ∧ h < (orientPair p b).2) ↔ (h < p.1 ∧ h < p.2) := by
  sorry

theorem orientPair_incidence {A : Type*} [DecidableEq A] (p : A × A) (b : Bool) (x : A) :
    (if (orientPair p b).1 = x then 1 else 0 : ℕ) +
      (if (orientPair p b).2 = x then 1 else 0 : ℕ) =
    (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0) := by
  sorry

theorem fibre_mass_preserved {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) : (∑ b, fibreMass w key b) = ∑ a, w a := by
  sorry

theorem retarget_fibre {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (b : B)
    (hold : fibreMass w key b = old b) (hb : old b ≠ 0) :
    fibreMass (retarget w key old target) key b = target b := by
  sorry

theorem retarget_normalized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ)
    (hold : ∀ b, fibreMass w key b = old b) (hpos : ∀ b, old b ≠ 0)
    (htarget : ∑ b, target b = 1) : (∑ x, retarget w key old target x) = 1 := by
  sorry

theorem retarget_conditionals {A B : Type*}
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (x : A)
    (hold : old (key x) ≠ 0) (htarget : target (key x) ≠ 0) :
    retarget w key old target x / target (key x) = w x / old (key x) := by
  sorry
end AlloppPriorChallenge
