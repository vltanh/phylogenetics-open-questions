module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SignedInversionsChallenge

noncomputable section

abbrev Location (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)
abbrev Cuts (n : ℕ) := Fin n × Fin n

def events (n : ℕ) : Finset (Cuts n) :=
  Finset.univ.filter (fun cut => cut.1 ≤ cut.2)

def inside {n : ℕ} (cut : Cuts n) (i : Fin n) : Prop :=
  cut.1 ≤ i ∧ i ≤ cut.2

instance {n : ℕ} (cut : Cuts n) (i : Fin n) : Decidable (inside cut i) :=
  inferInstanceAs (Decidable (cut.1 ≤ i ∧ i ≤ cut.2))

def reversePosition {n : ℕ} (cut : Cuts n) (i : Fin n) : Fin n :=
  if h : inside cut i then
    ⟨cut.1.val + cut.2.val - i.val, by
      have lower : cut.1.val ≤ i.val := h.1
      have upper : cut.2.val < n := cut.2.isLt
      omega⟩
  else i

def reverseOrientation {n : ℕ} (cut : Cuts n) (i : Fin n) (sign : Bool) : Bool :=
  if inside cut i then Bool.not sign else sign

def moveTag {n : ℕ} (cut : Cuts n) (x : Location n) : Location n :=
  (reversePosition cut x.1, reverseOrientation cut x.1 x.2)

def relocateWord {n : ℕ} (word : Word n) (cut : Cuts n) (after : Fin n) : Location n :=
  let before := reversePosition cut after
  (word.1 before, reverseOrientation cut after (word.2 before))

def findLabel {n : ℕ} (word : Word n) (label : Fin n) : Location n :=
  let i := word.1.symm label
  (i, word.2 i)

def originSuccessor {n : ℕ} (word : Word n) (first : Fin n) : Location n :=
  (word.1 first, word.2 first)

def changesTo {n : ℕ} (word : Word n) (first : Fin n) (outcome : Location n) : ℕ :=
  ((events n).filter (fun cut => relocateWord word cut first = outcome)).card

def startingWith {n : ℕ} (first : Fin n) (initial : Location n) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (fun word => originSuccessor word first = initial)

def switchRate (n : ℕ) : ℝ := (1 : ℝ) / (Nat.choose (n + 1) 2 : ℝ)

def stationaryRate {n : ℕ} (first : Fin n) (initial outcome : Location n) : ℝ :=
  switchRate n *
    ((∑ word ∈ startingWith first initial, (changesTo word first outcome : ℝ)) /
      ((startingWith first initial).card : ℝ))

def depth {n : ℕ} (i : Fin n) : ℕ := min (i.val + 1) (n - i.val)

def reflectionCount {n : ℕ} (i j : Fin n) : ℕ :=
  ((events n).filter (fun cut => inside cut i ∧ reversePosition cut i = j)).card

def wMatrix {n : ℕ} (i j : Fin n) : ℝ := (min (depth i) (depth j) : ℕ)

def coveringCount {n : ℕ} (i : Fin n) : ℕ := (i.val + 1) * (n - i.val)

def oddReversalGenerator {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  switchRate n * ∑ cut ∈ events n,
    (if inside cut i then -f (reversePosition cut i) - f i else 0)

def rowLoss (m : ℕ) (d y : ℝ) : ℝ :=
  (|d - y| + (m : ℝ) * |y| + |d - (m + 1 : ℝ) * y|) / 2

def crossover {k : ℕ} (n : ℕ) (weights offsets : Fin k → ℝ) (u : ℝ) : ℝ :=
  1/2 - (2 * (n : ℝ) - 1) * u + (4 * (n : ℝ) - 3) * ∑ j, weights j * Real.rpow u (offsets j)

def orientationSign (s : Bool) : ℝ := if s then 1 else -1

def twoRate {n : ℕ} (even odd : ℝ) (x y : Location n) : ℝ :=
  (1 - even) / (2 * (n : ℝ)) +
    if x.1 = y.1 then (even + orientationSign x.2 * orientationSign y.2 * odd) / 2 else 0

def equalInput {n : ℕ} (off : ℝ) (x y : Location n) : ℝ :=
  if x = y then 1 - (2 * (n : ℝ) - 1) * off else off

def pairing {n : ℕ} (even odd : ℝ) (left right : Location n → ℝ) : ℝ :=
  (∑ x, ∑ y, twoRate even odd x y * left x * right y) / (2 * (n : ℝ))

def squareMean {n : ℕ} (f : Fin n → ℝ) : ℝ := (∑ i, f i ^ 2) / (n : ℝ)

def tv {X : Type} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

end

end SignedInversionsChallenge

open scoped BigOperators

namespace SignedInversionsChallenge

/-- Theorem 1, deterministic update of a signed tag. -/
theorem signed_tag_projection {n : ℕ} (word : Word n) (cut : Cuts n) (label : Fin n) :
    let next := moveTag cut (findLabel word label)
    relocateWord word cut next.1 = (label, next.2) := by
  sorry

/-- Theorem 1, unique switching interval for a different absolute successor. -/
theorem absolute_successor_switch_count {n : ℕ} (word : Word n)
    (first other : Fin n) (hFirst : first.val = 0) (hOther : other ≠ word.1 first) :
    ((events n).filter (fun cut => (relocateWord word cut first).1 = other)).card = 1 := by
  sorry

/-- Equation (1), averaged signed successor rates. -/
theorem stationary_two_rate_projection {n : ℕ} (first : Fin n) (hFirst : first.val = 0)
    (initial outcome : Location n) (distinct : initial ≠ outcome) :
    stationaryRate first initial outcome =
      if initial.1 = outcome.1 then switchRate n else switchRate n / 2 := by
  sorry

/-- Section 3, interval reflection count at two positions. -/
theorem reflected_interval_count {n : ℕ} (i j : Fin n) :
    reflectionCount i j = min (depth i) (depth j) := by
  sorry

/-- Lemma 2, decomposition into nested indicator outer products. -/
theorem nested_interval_matrix_positive {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, wMatrix i j * x i * x j) =
      ∑ h : Fin n, (∑ i, if h.val + 1 ≤ depth i then x i else 0) ^ 2 := by
  sorry

/-- Equation (2), action on sign-odd functions. -/
theorem signed_position_generator_formula {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    oddReversalGenerator f i =
      -switchRate n * ((∑ j, wMatrix i j * f j) + (coveringCount i : ℝ) * f i) := by
  sorry

/-- Theorem 3, optimal equal-input row loss. -/
theorem best_equal_input_row (m : ℕ) (hm : 0 < m) (d : ℝ) (hd : 0 ≤ d) :
    IsLeast { loss | ∃ y, rowLoss m d y = loss } ((m : ℝ) * d / (m + 1 : ℝ)) := by
  sorry

/-- Theorem 3, exact total variation distances for the specified eigenvalues. -/
theorem pair_row_tv_errors {n : ℕ} (hn : 2 ≤ n) (x : Location n)
    (even odd fixedOdd : ℝ) (hOrdered : 0 ≤ fixedOdd ∧ fixedOdd ≤ odd ∧ odd ≤ even ∧ even ≤ 1) :
    tv (twoRate even odd x) (twoRate even fixedOdd x) = (odd - fixedOdd) / 2 ∧
      IsLeast { loss | ∃ off, 0 ≤ off ∧ off ≤ 1 / (2 * (n : ℝ)) ∧
        tv (twoRate even odd x) (equalInput off x) = loss }
        (((n : ℝ) - 1) / (2 * (n : ℝ) - 1) * (even - odd)) := by
  sorry

/-- Theorem 3, unique crossover under the spectral moment assumptions. -/
theorem unique_positive_crossover {k : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (weights offsets : Fin k → ℝ) (hWeight : ∀ j, 0 < weights j)
    (hOffset : ∀ j, 1 ≤ offsets j) (hHalf : (∑ j, weights j) = 1/2)
    (hDerivative : (∑ j, weights j * offsets j) = 1) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ crossover n weights offsets u = 0 := by
  sorry

/-- Section 4, attenuation of sign-odd contrasts. -/
theorem odd_contrast_attenuates {n : ℕ} (even odd : ℝ) (x : Location n) (f : Fin n → ℝ) :
    (∑ y, twoRate even odd x y * (orientationSign y.2 * f y.1)) =
      odd * orientationSign x.2 * f x.1 := by
  sorry

/-- Theorem 4, within-side and across-side moment contrast. -/
theorem quartet_same_minus_cross {n : ℕ} (hn : 0 < n) (even odd : ℝ)
    (f : Fin n → ℝ) (hCentered : (∑ i, f i) = 0) (pendantProduct : ℝ) :
    pendantProduct *
      (pairing even odd (fun x => f x.1 ^ 2) (fun _ => 1) -
        pairing even odd (fun x => f x.1) (fun x => f x.1)) =
      pendantProduct * squareMean f * (1 - even) := by
  sorry

/-- Theorem 4, expectation perturbation from total variation. -/
theorem linear_quartet_perturbation {X : Type} [Fintype X] (p q : X → ℝ)
    (contrast : X → ℝ) (hContrast : ∀ x, |contrast x| ≤ 2) :
    |(∑ x, p x * contrast x) - ∑ x, q x * contrast x| ≤ 4 * tv p q := by
  sorry

/-- Equation (6), multiple-event Poisson probability bound. -/
theorem poisson_multiple_event_bound (total : ℝ) (hTotal : 0 ≤ total) :
    1 - Real.exp (-total) * (1 + total) ≤ total ^ 2 / 2 := by
  sorry

/-- Theorem 4, strict separation under the contrast error. -/
theorem short_tree_contrast_selects_correct_split (idealWrong certifiedError : ℝ)
    (trueCorrect trueWrong : ℝ) (hCorrect : |trueCorrect| ≤ certifiedError)
    (hWrong : |trueWrong - idealWrong| ≤ certifiedError)
    (hSeparation : 2 * certifiedError < |idealWrong|) :
    |trueCorrect| < |trueWrong| := by
  sorry

end SignedInversionsChallenge
