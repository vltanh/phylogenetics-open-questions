module

public import Mathlib

/-! Independent statement environment. Deliberate holes occur only here.
These statements are supplied for future kernel/comparator verification;
the associated proof development is an uncompiled source-reviewed draft. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace BinaryNCM

open scoped BigOperators

abbrev Taxon := Fin 5
abbrev Topology := Fin 26
abbrev Character := Taxon → Bool
abbrev Params := Fin 7 → ℝ
abbrev Hidden := Fin 8
abbrev Vertex := Fin 128

/-- Positions 0,1 form the left cherry, 2,3 the right, and 4 is the singleton. -/
def tips : Topology → Fin 5 → Taxon := ![
  ![0, 1, 2, 3, 4],
  ![0, 1, 2, 4, 3],
  ![0, 1, 3, 4, 2],
  ![0, 2, 1, 3, 4],
  ![0, 2, 1, 4, 3],
  ![0, 2, 3, 4, 1],
  ![0, 3, 1, 2, 4],
  ![0, 3, 1, 4, 2],
  ![0, 3, 2, 4, 1],
  ![0, 4, 1, 2, 3],
  ![0, 4, 1, 3, 2],
  ![0, 4, 2, 3, 1],
  ![1, 2, 3, 4, 0],
  ![1, 3, 2, 4, 0],
  ![1, 4, 2, 3, 0],
  ![0, 1, 2, 3, 4],
  ![0, 2, 1, 3, 4],
  ![0, 3, 1, 2, 4],
  ![0, 4, 1, 2, 3],
  ![1, 2, 0, 3, 4],
  ![1, 3, 0, 2, 4],
  ![1, 4, 0, 2, 3],
  ![2, 3, 0, 1, 4],
  ![2, 4, 0, 1, 3],
  ![3, 4, 0, 1, 2],
  ![0, 1, 2, 3, 4]
]

/-- For topologies 15--24 only the left internal edge is present. -/
def leftActive (t : Topology) : Bool := decide (t.val < 25)
def rightActive (t : Topology) : Bool := decide (t.val < 15)

def leftRate (t : Topology) (p : Params) : ℝ := if leftActive t then p 5 else 0
def rightRate (t : Topology) (p : Params) : ℝ := if rightActive t then p 6 else 0

def bit (s : Hidden) (i : ℕ) : Bool := s.val.testBit i

def pairChar (a b : Taxon) : Character := fun x => decide (x = a ∨ x = b)

def pattern : Fin 4 → Character :=
  ![pairChar 0 1, pairChar 0 3, pairChar 1 3, pairChar 2 3]

/-- The two-state symmetric transition probability. -/
def transition (p : ℝ) (x y : Bool) : ℝ := if x = y then 1 - p else p

/-- Conditional probability of the observed and internal states, without the root factor.
The internal states are left, right, central; contracted edges have probability zero. -/
def term (t : Topology) (f : Character) (p : Params) (s : Hidden) : ℝ :=
  transition (p 0) (bit s 0) (f (tips t 0)) *
  transition (p 1) (bit s 0) (f (tips t 1)) *
  transition (p 2) (bit s 1) (f (tips t 2)) *
  transition (p 3) (bit s 1) (f (tips t 3)) *
  transition (p 4) (bit s 2) (f (tips t 4)) *
  transition (leftRate t p) (bit s 0) (bit s 2) *
  transition (rightRate t p) (bit s 1) (bit s 2)

/-- The actual hidden-state Markov sum; the root has the uniform distribution. -/
def probability (t : Topology) (f : Character) (p : Params) : ℝ :=
  (1 / 2) * ∑ s : Hidden, term t f p s

def InBox (u : ℝ) (p : Params) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ u

def corner (u : ℝ) (v : Vertex) : Params :=
  fun i => if v.val.testBit i.val then u else 0

/-- A finite maximum. `continuous_maximum` proves its equivalence to unrestricted
continuous optimization over the whole edge-parameter box. -/
noncomputable def siteML (u : ℝ) (t : Topology) (f : Character) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v : Vertex => probability t f (corner u v))

/-- The no-common-mechanism profile likelihood for (B+1)ab + B ad + B bd + cd. -/
noncomputable def profile (u : ℝ) (B : ℕ) (t : Topology) : ℝ :=
  siteML u t (pattern 0) ^ (B + 1) *
  siteML u t (pattern 1) ^ B *
  siteML u t (pattern 2) ^ B *
  siteML u t (pattern 3)

def IsML (u : ℝ) (B : ℕ) (t : Topology) : Prop :=
  ∀ s, profile u B s ≤ profile u B t

def mutation (x y : Bool) : ℕ := if x = y then 0 else 1

/-- Eight is a sentinel larger than any feasible five-leaf extension cost.
A contracted edge forces its endpoints to have the same state. -/
def changes (t : Topology) (f : Character) (s : Hidden) : ℕ :=
  if ((!leftActive t) && (bit s 0 != bit s 2)) ||
     ((!rightActive t) && (bit s 1 != bit s 2)) then 8 else
  mutation (bit s 0) (f (tips t 0)) +
  mutation (bit s 0) (f (tips t 1)) +
  mutation (bit s 1) (f (tips t 2)) +
  mutation (bit s 1) (f (tips t 3)) +
  mutation (bit s 2) (f (tips t 4)) +
  (if leftActive t then mutation (bit s 0) (bit s 2) else 0) +
  (if rightActive t then mutation (bit s 1) (bit s 2) else 0)

def siteScore (t : Topology) (f : Character) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Hidden => changes t f s)

def dataScore (B : ℕ) (t : Topology) : ℕ :=
  (B + 1) * siteScore t (pattern 0) + B * siteScore t (pattern 1) +
  B * siteScore t (pattern 2) + siteScore t (pattern 3)

def IsMP (B : ℕ) (t : Topology) : Prop := ∀ s, dataScore B t ≤ dataScore B s

def boost (u : ℝ) : ℝ := 2 * (1 - u) ^ 2

def cherryValue (u : ℝ) : ℝ := u / 2
def crossValue (u : ℝ) : ℝ := u ^ 2 / 2
def singletonValue (u : ℝ) : ℝ := u ^ 2 * (1 - u) ^ 2

def baseLikelihood (u : ℝ) (B : ℕ) : ℝ :=
  cherryValue u ^ (B + 2) * crossValue u ^ (2 * B)

def alternativeLower (u : ℝ) (B : ℕ) : ℝ :=
  cherryValue u ^ (B + 1) * singletonValue u ^ (2 * B + 1)

end BinaryNCM
-- END SHARED DEFINITIONS

namespace BinaryNCMChallenge

open scoped BigOperators

open BinaryNCM

/- Theorem 1(a) -/
theorem unique_mp (B : ℕ) (t : Topology) : IsMP B t ↔ t = 0 := by
  sorry

/- Theorem 1(a), first score -/
theorem base_score (B : ℕ) : dataScore B 0 = 5 * B + 2 := by
  sorry

/- Theorem 1(a), second score -/
theorem alternative_score (B : ℕ) : dataScore B 1 = 5 * B + 3 := by
  sorry

/- Lemma 4, continuous box maximum -/
theorem continuous_maximum {u : ℝ} (hu : 0 ≤ u) (t : Topology) (f : Character) :
    (∀ p, InBox u p → probability t f p ≤ siteML u t f) ∧
      ∃ p, InBox u p ∧ probability t f p = siteML u t f := by
  sorry

/- Lemma 4, independent sites -/
theorem independent_sites_maximum {ι : Type*} [Fintype ι]
    {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) (t : Topology) (f : ι → Character) :
    (∀ p : ι → Params, (∀ i, InBox u (p i)) →
      (∏ i, probability t (f i) (p i)) ≤ ∏ i, siteML u t (f i)) ∧
    ∃ p : ι → Params, (∀ i, InBox u (p i)) ∧
      (∏ i, probability t (f i) (p i)) = ∏ i, siteML u t (f i) := by
  sorry

/- Lemma 5, cherry maximum -/
theorem cherry_maximum {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pairChar 0 1) = cherryValue u := by
  sorry

/- Lemma 5, cross-cherry maximum -/
theorem cross_maximum {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pairChar 0 2) = crossValue u := by
  sorry

/- Theorem 1(b) -/
theorem base_likelihood {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) (B : ℕ) :
    profile u B 0 = baseLikelihood u B := by
  sorry

/- Theorem 1(c) -/
theorem alternative_likelihood_lower {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2)
    (B : ℕ) : alternativeLower u B ≤ profile u B 1 := by
  sorry

/- Theorem 1(d) -/
theorem competitor_beats_mp {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) :
    profile u B 0 < profile u B 1 := by
  sorry

/- Theorem 1(e) -/
theorem strict_global_conflict {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) (t : Topology) :
    IsMP B t → ¬ IsML u B t := by
  sorry

/- Theorem 1(e), nonempty ML set -/
theorem exists_nonparsimony_ml {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) :
    ∃ t : Topology, IsML u B t ∧ ¬ IsMP B t := by
  sorry

/- Corollary 2(a) -/
theorem amplifier_exists {u : ℝ} (hu : 0 < u) (hr : 1 < boost u) :
    ∃ B : ℕ, 1 < u * boost u ^ (2 * B + 1) := by
  sorry

/- Corollary 2(b) -/
theorem conflict_for_every_low_cap {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (hr : 1 < boost u) :
    ∃ B : ℕ, (∀ t : Topology, IsMP B t ↔ t = 0) ∧
      (∀ t : Topology, IsMP B t → ¬ IsML u B t) ∧
      ∃ t : Topology, IsML u B t := by
  sorry

/- Corollary 3(a) -/
theorem eight_site_conflict :
    (∀ t : Topology, IsMP 2 t ↔ t = 0) ∧
    dataScore 2 0 = 12 ∧ dataScore 2 1 = 13 ∧
    (∀ t : Topology, IsMP 2 t → ¬ IsML (1 / 8) 2 t) ∧
    ∃ t : Topology, IsML (1 / 8) 2 t := by
  sorry

/- Corollary 3(b) -/
theorem twenty_site_conflict :
    (∀ t : Topology, IsMP 6 t ↔ t = 0) ∧
    dataScore 6 0 = 32 ∧ dataScore 6 1 = 33 ∧
    (∀ t : Topology, IsMP 6 t → ¬ IsML (1 / 4) 6 t) ∧
    ∃ t : Topology, IsML (1 / 4) 6 t := by
  sorry

end BinaryNCMChallenge
