import Mathlib

noncomputable section

namespace WeightCertificates

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS

abbrev Row := Fin 3 → ℝ

def Inside (lo hi r : Row) : Prop :=
  ∀ j, lo j ≤ r j ∧ r j ≤ hi j

def PositiveBox (lo hi : Row) : Prop :=
  ∀ j, 0 < lo j ∧ lo j ≤ hi j

def weight (r : Row) (j : Fin 3) : ℝ :=
  r j / (r 0 + r 1 + r 2)

def comparison (a b c : ℝ) : ℝ := (b - a) / (a + b + c)

def otherEndpoint (a b lo hi : ℝ) : ℝ := if a ≤ b then lo else hi

def third (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- An attaining row for the largest advantage of `b` over `a`. -/
def rowWitness (lo hi : Row) (a b : Fin 3) : Row := fun j =>
  if j = a then lo j else if j = b then hi j
  else otherEndpoint (lo a) (hi b) (lo j) (hi j)

def rowBound (lo hi : Row) (a b : Fin 3) : ℝ :=
  weight (rowWitness lo hi a b) b - weight (rowWitness lo hi a b) a

def score {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (r : Q → Row) (t : T) : ℝ :=
  ∑ q, weight (r q) (view t q)

def boundScore {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row) (target t : T) : ℝ :=
  ∑ q, rowBound (lo q) (hi q) (view target q) (view t q)

def Feasible {Q : Type*} (lo hi r : Q → Row) : Prop :=
  ∀ q, Inside (lo q) (hi q) (r q)

def RobustUnique {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row) (target : T) : Prop :=
  ∀ r, Feasible lo hi r → ∀ t ∈ C, t ≠ target → score view r t < score view r target

def RobustOptimal {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row) (target : T) : Prop :=
  ∀ r, Feasible lo hi r → ∀ t ∈ C, score view r t ≤ score view r target

def linearScore {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (t : T) : ℝ :=
  ∑ q, w q (view t q)

-- END SHARED DEFINITIONS

end WeightCertificates

namespace WeightCertificatesChallenge

open WeightCertificates
open scoped BigOperators

theorem rowBound_formula (lo hi : Row) (a b : Fin 3) (hab : a ≠ b) :
    rowBound lo hi a b = comparison (lo a) (hi b)
      (otherEndpoint (lo a) (hi b) (lo (third a b)) (hi (third a b))) := by
  sorry

theorem normalized_row_sharp (lo hi : Row) (hbox : PositiveBox lo hi) (a b : Fin 3) :
    (∀ r, Inside lo hi r → weight r b - weight r a ≤ rowBound lo hi a b) ∧
      (Inside lo hi (rowWitness lo hi a b) ∧
       weight (rowWitness lo hi a b) b - weight (rowWitness lo hi a b) a =
         rowBound lo hi a b) := by
  sorry

theorem advantage_le {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target t : T)
    (r : Q → Row) (hr : Feasible lo hi r) :
    score view r t - score view r target ≤ boundScore view lo hi target t := by
  sorry

theorem advantage_attained {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target t : T) :
    ∃ r, Feasible lo hi r ∧
      score view r t - score view r target = boundScore view lo hi target t := by
  sorry

theorem robust_unique_iff {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target : T) (_htarget : target ∈ C) :
    RobustUnique C view lo hi target ↔
      ∀ t ∈ C, t ≠ target → boundScore view lo hi target t < 0 := by
  sorry

theorem robust_optimal_iff {Q T : Type*} [Fintype Q]
    (C : Finset T) (view : T → Q → Fin 3) (lo hi : Q → Row)
    (hbox : ∀ q, PositiveBox (lo q) (hi q)) (target : T) (_htarget : target ∈ C) :
    RobustOptimal C view lo hi target ↔
      ∀ t ∈ C, boundScore view lo hi target t ≤ 0 := by
  sorry

theorem row_shift {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (offset : Q → ℝ) (t : T) :
    linearScore view (fun q j => w q j + offset q) t =
      linearScore view w t + ∑ q, offset q := by
  sorry

theorem pointwise_certificate {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (w : Q → Fin 3 → ℝ) (target t : T)
    (hweak : ∀ q, w q (view t q) ≤ w q (view target q))
    (hstrict : ∃ q, w q (view t q) < w q (view target q)) :
    linearScore view w t < linearScore view w target := by
  sorry

theorem transformed_scores_prefer {Q T : Type*} [Fintype Q]
    (view : T → Q → Fin 3) (s : Q → Row) (f : Q → ℝ → ℝ) (target t : T)
    (hpos : ∀ q j, 0 < f q (s q j))
    (hanti : ∀ q, StrictAntiOn (f q) (Set.range (s q)))
    (hmin : ∀ q j, j ≠ view target q → s q (view target q) < s q j)
    (hdiff : ∃ q, view t q ≠ view target q) :
    score view (fun q j => f q (s q j)) t <
      score view (fun q j => f q (s q j)) target := by
  sorry

end WeightCertificatesChallenge
