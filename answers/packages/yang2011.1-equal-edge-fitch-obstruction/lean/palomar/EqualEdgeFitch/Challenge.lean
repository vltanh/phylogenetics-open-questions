import Mathlib

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000
set_option Elab.async false

namespace EqualEdgeFitchChallenge

abbrev Key := Fin 7 × Fin 7

def maxLabel (w : List ℕ) : ℕ := w.foldl max 0

def patterns : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 => (patterns n).flatMap fun w =>
      (List.range (maxLabel w + 2)).map fun a => w ++ [a]

@[irreducible] def histories : Finset (List ℕ) := (patterns 6).toFinset

def edges : List (ℕ × ℕ) := [(0,1), (0,2), (1,3), (1,4), (2,5), (2,6)]

def changes (w : List ℕ) : ℕ :=
  (edges.filter fun e => decide (w.getD e.1 0 ≠ w.getD e.2 0)).length

def fitch (a b : Finset ℕ) : Finset ℕ :=
  if (a ∩ b).Nonempty then a ∩ b else a ∪ b

def rootSet (w : List ℕ) : Finset ℕ :=
  fitch (fitch {w.getD 3 0} {w.getD 4 0})
        (fitch {w.getD 5 0} {w.getD 6 0})

/-- Twelve times the success probability under uniform root tie breaking. -/
def score (w : List ℕ) : ℕ :=
  if 0 ∈ rootSet w then 12 / (rootSet w).card else 0

def key (w : List ℕ) : Key :=
  (⟨maxLabel w % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨changes w % 7, Nat.mod_lt _ (by decide)⟩)

/-- Ordered choices of distinct nonroot colours. It vanishes if too many are used. -/
def multiplicity (r k : ℕ) : ℕ := ∏ j ∈ Finset.range k, (r - (j + 1))

def weight (r : ℕ) (q p : ℝ) (w : List ℕ) : ℝ :=
  (multiplicity r (maxLabel w) : ℝ) * q ^ (6 - changes w) * p ^ changes w

def mass (r : ℕ) (q p : ℝ) : ℝ := ∑ w ∈ histories, weight r q p w

def accuracyRaw (r : ℕ) (q p : ℝ) : ℝ :=
  ∑ w ∈ histories, (score w : ℝ) / 12 * weight r q p w

def conservation (r : ℝ) (x : ℝ) : ℝ := (1 + (r - 1) * x) / r

def substitution (r : ℝ) (x : ℝ) : ℝ := (1 - x) / r

def accuracy (r : ℕ) (x : ℝ) : ℝ :=
  accuracyRaw r (conservation r x) (substitution r x)

/-- Retain one of the four leaves, two equal edges from the root. -/
def singleLeaf (r : ℝ) (x : ℝ) : ℝ :=
  conservation r x ^ 2 + (r - 1) * substitution r x ^ 2

def histogram (a : Key) : ℕ :=
  ∑ w ∈ histories, if key w = a then score w else 0

def massHistogram (a : Key) : ℕ :=
  ∑ w ∈ histories, if key w = a then 1 else 0

def scoreRows : List (List ℕ) :=
  [[12,0,0,0,0,0,0],
   [0,60,84,72,84,60,12],
   [0,0,88,188,300,284,220],
   [0,0,0,44,176,236,324],
   [0,0,0,0,12,48,120],
   [0,0,0,0,0,0,12],
   [0,0,0,0,0,0,0]]

def massRows : List (List ℕ) :=
  [[1,0,0,0,0,0,0],
   [0,6,15,20,15,6,1],
   [0,0,15,60,105,90,31],
   [0,0,0,20,90,150,90],
   [0,0,0,0,15,60,65],
   [0,0,0,0,0,6,15],
   [0,0,0,0,0,0,1]]

def scoreTable (a : Key) : ℕ := (scoreRows.getD a.1.val []).getD a.2.val 0

def massTable (a : Key) : ℕ := (massRows.getD a.1.val []).getD a.2.val 0

def falling (r : ℝ) (k : Fin 7) : ℝ :=
  match k.val with
  | 0 => 1
  | 1 => r - 1
  | 2 => (r - 1) * (r - 2)
  | 3 => (r - 1) * (r - 2) * (r - 3)
  | 4 => (r - 1) * (r - 2) * (r - 3) * (r - 4)
  | 5 => (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r - 5)
  | _ => (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r - 5) * (r - 6)

def cubic (r x : ℝ) : ℝ :=
  -2 * (r - 2)^2 * x^3 + 6 * (r - 1) * (r - 2) * x^2
  - r * (r - 5) * x + 5 * r - 4

def deficit (r : ℝ) : ℝ :=
  11 * (r - 1) * (37*r^2 - 4576*r + 3388) / (4478976*r^3)

def alphabetLimit : ℝ := 407 / 4478976

theorem history_count : histories.card = 877 ∧ (patterns 6).Nodup := by
  sorry

theorem pattern_bounds : ∀ w ∈ histories,
    w.length = 7 ∧ maxLabel w < 7 ∧ changes w < 7 ∧
    0 < (rootSet w).card ∧ (rootSet w).card ≤ 4 := by
  sorry

theorem payoff_exact : ∀ w ∈ histories,
    (score w : ℚ) / 12 =
      if 0 ∈ rootSet w then 1 / ((rootSet w).card : ℚ) else 0 := by
  sorry

theorem score_histogram_exact : ∀ a : Key, histogram a = scoreTable a := by
  sorry

theorem mass_histogram_exact : ∀ a : Key, massHistogram a = massTable a := by
  sorry

theorem accuracy_grouped (r : ℕ) (q p : ℝ) :
    accuracyRaw r q p =
      (∑ a : Key, (histogram a : ℝ) * (multiplicity r a.1.val : ℝ) *
        q ^ (6 - a.2.val) * p ^ a.2.val) / 12 := by
  sorry

theorem mass_grouped (r : ℕ) (q p : ℝ) :
    mass r q p = ∑ a : Key, (massHistogram a : ℝ) *
      (multiplicity r a.1.val : ℝ) * q ^ (6 - a.2.val) * p ^ a.2.val := by
  sorry

theorem normalized_mass (r : ℕ) (hr : 2 ≤ r) (q p : ℝ)
    (hn : q + ((r : ℝ)-1)*p = 1) : mass r q p = 1 := by
  sorry

theorem weights_nonnegative (r : ℕ) (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (w : List ℕ) : 0 ≤ weight r q p w := by
  sorry

theorem physical_channel (r x : ℝ) (hr : 2 ≤ r) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ substitution r x ∧ 0 ≤ conservation r x ∧
    conservation r x ≤ 1 ∧ conservation r x + (r-1)*substitution r x = 1 := by
  sorry

theorem physical_mass (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    mass r (conservation r x) (substitution r x) = 1 := by
  sorry

theorem single_leaf_formula (r x : ℝ) (hr : r ≠ 0) :
    singleLeaf r x = (1 + (r-1)*x^2)/r := by
  sorry

theorem accuracy_formula (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    accuracy r x - singleLeaf r x =
      ((r : ℝ)-1)*x^2*(1-x)*cubic r x / (3*(r : ℝ)^3) := by
  sorry

theorem sign_criterion (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : 0 < x) (hx1 : x < 1) :
    accuracy r x < singleLeaf r x ↔ cubic r x < 0 := by
  sorry

theorem fixed_signal_formula (r : ℕ) (hr : 2 ≤ r) :
    singleLeaf r (1/12) - accuracy r (1/12) = deficit r := by
  sorry

theorem witness_123 :
    singleLeaf 123 (1/12) = 133/8856 ∧
    accuracy 123 (1/12) = 62585921305/4167389316096 ∧
    singleLeaf 123 (1/12) - accuracy 123 (1/12) = 210023/4167389316096 := by
  sorry

theorem cubic_small_alphabet (r x : ℝ) (hr : 2 ≤ r) (hr122 : r ≤ 122)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 < cubic r x := by
  sorry

theorem dominance_through_122 (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 122)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    singleLeaf r x ≤ accuracy r x := by
  sorry

theorem strict_dominance_through_122 (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 122)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    singleLeaf r x < accuracy r x := by
  sorry

theorem uniform_counterexamples (r : ℕ) (hr : 123 ≤ r) :
    accuracy r (1/12) < singleLeaf r (1/12) := by
  sorry

theorem sharp_alphabet_cutoff (r : ℕ) (hr : 2 ≤ r) :
    (∃ x : ℝ, 0 < x ∧ x < 1 ∧ accuracy r x < singleLeaf r x) ↔ 123 ≤ r := by
  sorry

theorem alphabet_limit_error (r : ℝ) (hr : 2 ≤ r) :
    0 < alphabetLimit - deficit r ∧
    alphabetLimit - deficit r ≤ 50743 / (4478976*r) := by
  sorry

end EqualEdgeFitchChallenge
