import Mathlib

set_option autoImplicit false

namespace ForwardExponent

open scoped BigOperators

def hitMode (q : ℝ) : Prop := q = 0 ∨ q = 1 / 2

noncomputable def nullLoop (L : ℕ) : ℝ := (L : ℝ) / (L + 1)

noncomputable def flankLoop (L : ℕ) (q : ℝ) : ℝ := (L : ℝ) / (L + 2 + q / (1 - q))

noncomputable def layoutFactor (L : ℕ) (q : ℝ) : ℝ :=
  (1 - q) * (1 - flankLoop L q)^2 * (flankLoop L q)^L /
    ((1 - nullLoop L) * (nullLoop L)^L)

abbrev Interval (L : ℕ) := Fin L × Fin L

def intervalLength {L : ℕ} (I : Interval L) : ℕ := I.2.val + 1 - I.1.val

def intervalPositions {L : ℕ} (I : Interval L) : Finset (Fin L) :=
  Finset.Icc I.1 I.2

noncomputable def layouts (L : ℕ) : Finset (Finset (Interval L)) := by
  classical
  exact Finset.univ.filter fun F =>
    F.Nonempty ∧ (∀ I ∈ F, I.1 ≤ I.2) ∧
      (∀ I ∈ F, ∀ J ∈ F, I ≠ J → I.2 < J.1 ∨ J.2 < I.1)

noncomputable def rawOdds {A : Type} {L : ℕ} (q : ℝ)
    (domainOdds : (Fin L → A) → Interval L → ℝ) (x : Fin L → A) : ℝ :=
  layoutFactor L q * ∑ F ∈ layouts L,
    (q * (1 - flankLoop L q))^(F.card - 1) *
      ∏ I ∈ F, domainOdds x I / (flankLoop L q) ^ intervalLength I

noncomputable def nullExpectation {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (g : (Fin L → A) → ℝ) : ℝ := by
  classical
  exact ∑ x : Fin L → A, (∏ i : Fin L, r (x i)) * g x

noncomputable def oddsAt {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (conditioned : Bool) (D : (Fin L → A) → ℝ) (x : Fin L → A) : ℝ :=
  if conditioned then D x / nullExpectation r D else D x

noncomputable def thresholdEvent {A : Type} {L : ℕ} (D : (Fin L → A) → ℝ)
    (s : ℝ) (x : Fin L → A) : ℝ :=
  if Real.exp s ≤ D x then 1 else 0


noncomputable def logTail {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ) (s : ℝ) : ℝ :=
  -Real.log (nullExpectation r (thresholdEvent D s)) / s

noncomputable def nullLetter (_ : Bool) : ℝ := 1 / 2

noncomputable def biasedOdds (a : Bool) : ℝ := if a then 7 / 4 else 1 / 4

noncomputable def rho : ℝ := 4 / 5

noncomputable def squareTilt (a : Bool) : ℝ :=
  nullLetter a * (rho * biasedOdds a)^2

noncomputable def twoLengthMass (ell : ℕ) : ℝ :=
  match ell with
  | 0 => 0
  | 1 => 2 / 3
  | 2 => 1 / 6
  | k + 3 => rho ^ k / 30

noncomputable def twoDomainOdds {L : ℕ} (x : Fin L → Bool) (I : Interval L) : ℝ :=
  twoLengthMass (intervalLength I) * ∏ i ∈ intervalPositions I, biasedOdds (x i)

noncomputable def fragmentWeight (N : ℕ) : ℝ := 2 / ((N : ℝ) * (N + 1))

noncomputable def insertionMass {N : ℕ} (J : Interval N) (k : ℕ) : ℝ :=
  if J.1.val = 0 ∧ 1 ≤ J.2.val then
    match k with
    | 0 => 1 / 2
    | t + 1 => (1 / 10) * rho ^ t
  else
    if k = 0 then 1 else 0

noncomputable def paddedDomainOdds {L : ℕ} (N : ℕ)
    (x : Fin L → Bool) (I : Interval L) : ℝ :=
  fragmentWeight N * ∑ J : Interval N,
    if J.1 ≤ J.2 ∧ intervalLength J ≤ intervalLength I then
      let k := intervalLength I - intervalLength J
      insertionMass J k * ∏ i ∈ intervalPositions I,
        if J.1.val + (i.val - I.1.val) < 2 + k then biasedOdds (x i) else 1
    else 0

noncomputable def ungappedDomainOdds {A : Type} {N L : ℕ} [Inhabited A]
    (r : A → ℝ) (Q : Fin N → A → ℝ) (x : Fin L → A) (I : Interval L) : ℝ :=
  fragmentWeight N * ∑ J : Interval N,
    if J.1 ≤ J.2 ∧ intervalLength J = intervalLength I then
      ∏ i ∈ intervalPositions J,
        let pos := I.1.val + (i.val - J.1.val)
        let a := if h : pos < L then x ⟨pos, h⟩ else default
        Q i a / r a
    else 0

noncomputable def entropy {A : Type} [Fintype A] (r p : A → ℝ) : ℝ :=
  ∑ a : A, p a * Real.log (p a / r a)

end ForwardExponent
