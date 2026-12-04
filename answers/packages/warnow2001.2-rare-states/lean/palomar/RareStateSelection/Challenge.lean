import Mathlib

namespace RareStateSelection

noncomputable section

abbrev State := Fin 4

def replace (epsilon : ℝ) (state : State) : ℝ :=
  if state = 0 then 1 - epsilon else epsilon / 3

def equalInput (theta : ℝ) (pi : State → ℝ) : Matrix State State ℝ :=
  fun parent child => (if parent = child then theta else 0) + (1 - theta) * pi child

inductive Branch (X : Type) where
  | leaf (taxon : X)
  | fork (left right : Branch X)

open Branch

structure Tree (X : Type) where
  first : Branch X
  second : Branch X
  third : Branch X

def branchWeight {X : Type} (theta : ℝ) (pi : State → ℝ) (tipColors : X → State) :
    Branch X → State → ℝ
  | leaf x, parent => equalInput theta pi parent (tipColors x)
  | fork left right, parent =>
    ∑ state, equalInput theta pi parent state *
      branchWeight theta pi tipColors left state * branchWeight theta pi tipColors right state

def siteLaw {X : Type} (theta : ℝ) (pi : State → ℝ) (T : Tree X) (tipColors : X → State) : ℝ :=
  (∑ state, branchWeight theta pi tipColors T.first state *
    branchWeight theta pi tipColors T.second state *
    branchWeight theta pi tipColors T.third state) / 4

abbrev SpineLabel (m : ℕ) := Fin 4 ⊕ (Fin (m - 1) ⊕ Bool)

def tailBranch {m : ℕ} (alternative : Bool) : Branch (SpineLabel m) :=
  if alternative then fork (fork (leaf (.inl 0)) (leaf (.inl 2)))
      (fork (leaf (.inl 1)) (leaf (.inl 3)))
  else fork (fork (leaf (.inl 0)) (leaf (.inl 1))) (fork (leaf (.inl 2)) (leaf (.inl 3)))

def withStem {m : ℕ} (alternative : Bool) : List (Fin (m - 1)) → Branch (SpineLabel m)
  | [] => tailBranch alternative
  | head :: rest => fork (leaf (.inr (.inl head))) (withStem alternative rest)

def spine (m : ℕ) (alternative : Bool) : Tree (SpineLabel m) :=
  ⟨leaf (.inr (.inr false)), leaf (.inr (.inr true)),
    withStem alternative (List.finRange (m - 1))⟩

def experiment (m : ℕ) (theta epsilon : ℝ) (alternative : Bool) :
    (SpineLabel m → State) → ℝ :=
  siteLaw theta (replace epsilon) (spine m alternative)

def iidLaw {Ω : Type} (P : Ω → ℝ) {k : ℕ} (patterns : Fin k → Ω) : ℝ :=
  ∏ i, P (patterns i)

def tv {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  (∑ i, |P i - Q i|) / 2

def squaredHellinger {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ) : ℝ :=
  ∑ i, (Real.sqrt (P i) - Real.sqrt (Q i)) ^ 2

def rareBound (m : ℕ) (theta epsilon : ℝ) : ℝ :=
  (3 / 4 : ℝ) * theta ^ m + (1 + 12 * (1 - theta)) * epsilon

def eventMass {Ω : Type} (P : Ω → ℝ) (event : Finset Ω) : ℝ :=
  ∑ x ∈ event, P x

def probabilityVector {Ω : Type} [Fintype Ω] (P : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

def covariance {Ω : Type} [DecidableEq Ω]
    (P : Ω → ℝ) (events : Fin 4 → Finset Ω) (i j : Fin 4) : ℝ :=
  eventMass P (events i ∩ events j) - eventMass P (events i) * eventMass P (events j)

def likelihoodTail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (fits : Set (Ω → ℝ)) (k : ℕ) (crossing : ℝ) : ℝ := by
  classical
  exact ∑ x : Fin k → Ω,
    if ∃ Q ∈ fits, crossing * iidLaw P x ≤ iidLaw Q x then iidLaw P x else 0

end
end RareStateSelection

namespace RareStateSelection

noncomputable section

theorem equal_input_fixed_determinant (theta epsilon : ℝ) :
    (equalInput theta (replace epsilon)).det = theta ^ 3 := by
  sorry

theorem shared_stem_tv_bound (m : ℕ) (hm : 1 ≤ m) (theta epsilon : ℝ)
    (positive : 0 < theta) (short : theta < 1) (nonnegative : 0 ≤ epsilon) (mass : epsilon ≤ 1) :
    tv (experiment m theta epsilon false) (experiment m theta epsilon true) ≤
      rareBound m theta epsilon := by
  sorry

theorem two_candidate_selection_bound (m k : ℕ) (hm : 1 ≤ m) (theta epsilon : ℝ)
    (positive : 0 < theta) (short : theta < 1) (nonnegative : 0 ≤ epsilon) (mass : epsilon ≤ 1)
    (chooseSecond : (Fin k → SpineLabel m → State) → ℝ)
    (decision : ∀ x, chooseSecond x ∈ Set.Icc (0 : ℝ) 1) :
    let P := experiment m theta epsilon false
    let Q := experiment m theta epsilon true
    (∑ x, iidLaw P x * (1 - chooseSecond x) + iidLaw Q x * chooseSecond x) / 2 ≤
      (1 + (k : ℝ) * rareBound m theta epsilon) / 2 := by
  sorry

theorem hellinger_event_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (event : Finset Ω) :
    |eventMass P event - eventMass Q event| ≤
      2 * Real.sqrt (squaredHellinger P Q * eventMass P event) + squaredHellinger P Q := by
  sorry

theorem normalized_edge_correlation {p q theta lo hi : ℝ}
    (positive : 0 < p) (upper : p ≤ 3/4) (child : 0 < q)
    (decreases : q ≤ p) (retained : theta * p ≤ q)
    (lo_pos : 0 < lo) (lo_le : lo ≤ theta) (theta_le : theta ≤ hi) (hi_lt : hi < 1) :
    let correlation := theta * Real.sqrt (p * (1 - p) / (q * (1 - q)))
    lo / 2 ≤ correlation ∧ correlation ≤ Real.sqrt hi := by
  sorry

theorem quartet_hellinger_gap {Ω : Type} [Fintype Ω] [DecidableEq Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q)
    (event : Fin 4 → Finset Ω) (s t a eta hi : ℝ)
    (positive : 0 < s) (massBound : ∀ i, eventMass P (event i) ≤ t)
    (targetMass : s ≤ t) (signal : 0 < a) (signalUpper : a ≤ 1)
    (eta_pos : 0 < eta) (eta_lt : eta < 1)
    (retainsGap : hi * (1 + eta) ^ 2 < (1 - eta) ^ 2)
    (positiveCov : ∀ i j, i ≠ j → a * s / 4 ≤ covariance P event i j)
    (trueLeft : covariance P event 0 2 * covariance P event 1 3 ≤
      hi * (covariance P event 0 1 * covariance P event 2 3))
    (trueRight : covariance P event 0 3 * covariance P event 1 2 ≤
      hi * (covariance P event 0 1 * covariance P event 2 3))
    (disagrees : covariance Q event 0 1 * covariance Q event 2 3 ≤
        covariance Q event 0 2 * covariance Q event 1 3 ∨
      covariance Q event 0 1 * covariance Q event 2 3 ≤
        covariance Q event 0 3 * covariance Q event 1 2) :
    (eta * a * s) ^ 2 / (4096 * t) ≤ squaredHellinger P Q := by
  sorry

theorem finite_rounded_likelihood_tail {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (P : Ω → ℝ) (hP : probabilityVector P) (fits : Set (Ω → ℝ))
    (grid : Finset (Ω → ℝ)) (sigma : ℝ) (positive : 0 < sigma) (k : ℕ)
    (cover : ∀ Q ∈ fits, ∃ R ∈ grid,
      probabilityVector R ∧ (3 * sigma / 4) ^ 2 ≤ squaredHellinger P R ∧
      ∀ x, Real.exp (-sigma ^ 2 / 32) * Q x ≤ R x) :
    likelihoodTail P fits k (Real.exp (- (k : ℝ) * sigma ^ 2 / 16)) ≤
      (grid.card : ℝ) * Real.exp (- (k : ℝ) * sigma ^ 2 / 8) := by
  sorry

end
end RareStateSelection
