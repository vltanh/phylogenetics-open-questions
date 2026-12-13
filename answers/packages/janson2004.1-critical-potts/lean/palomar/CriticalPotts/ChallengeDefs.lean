import Mathlib

/-! Finite channel and posterior definitions for critical Potts broadcasting. -/

noncomputable section

open scoped BigOperators

namespace CriticalPotts

abbrev Channel (q : ℕ) (Y : Type*) := Fin q → Y → ℝ

def IsChannel {q : ℕ} {Y : Type*} [Fintype Y] (E : Channel q Y) : Prop :=
  (∀ i y, 0 ≤ E i y) ∧ ∀ i, (∑ y, E i y) = 1

def FullSupport {q : ℕ} (ν : Fin q → ℝ) : Prop :=
  (∀ i, 0 < ν i) ∧ (∑ i, ν i) = 1

def stateAverage {q : ℕ} (f : Fin q → ℝ) : ℝ :=
  (∑ i, f i) / (q : ℝ)

def marginal {q : ℕ} {Y : Type*} (E : Channel q Y) (y : Y) : ℝ :=
  stateAverage (fun i => E i y)

/-- The value at zero marginal mass makes no contribution to the moments. -/
def posterior {q : ℕ} {Y : Type*} (E : Channel q Y) (y : Y) (i : Fin q) : ℝ :=
  if marginal E y = 0 then 0 else E i y / marginal E y - 1

def posteriorMass {q : ℕ} {Y : Type*} [Fintype Y]
    (E : Channel q Y) (u : Fin q → ℝ) : ℝ := by
  classical
  exact ∑ y, if posterior E y = u then marginal E y else 0

def IsSymmetric {q : ℕ} {Y : Type*} [Fintype Y] (E : Channel q Y) : Prop :=
  ∀ (e : Equiv.Perm (Fin q)) (u : Fin q → ℝ),
    posteriorMass E (u ∘ e) = posteriorMass E u

def squaredNorm {q : ℕ} (u : Fin q → ℝ) : ℝ :=
  stateAverage (fun i => (u i)^2)

def moment {q : ℕ} {Y : Type*} [Fintype Y] (E : Channel q Y) (k : ℕ) : ℝ :=
  ∑ y, marginal E y * (squaredNorm (posterior E y))^k

def walshCoefficient (i : Fin 3) (u : Fin 4 → ℝ) : ℝ :=
  match i.val with
  | 0 => (u 0 - u 1 + u 2 - u 3) / 4
  | 1 => (u 0 + u 1 - u 2 - u 3) / 4
  | _ => (u 0 - u 1 - u 2 + u 3) / 4

def signedThird {Y : Type*} [Fintype Y] (E : Channel 4 Y) : ℝ :=
  ∑ y, marginal E y * ∏ i : Fin 3, walshCoefficient i (posterior E y)

def reset {q : ℕ} (ε : ℝ) (ν : Fin q → ℝ) : Channel q (Fin q) :=
  fun i j => (1 - ε) * (if i = j then 1 else 0) + ε * ν j

def potts (q : ℕ) («λ» : ℝ) : Channel q (Fin q) :=
  reset (1 - «λ») (fun _ => 1 / (q : ℝ))

def erasure (q : ℕ) (e : ℝ) : Channel q (Option (Fin q)) :=
  fun i y => match y with
    | none => e
    | some j => if i = j then 1 - e else 0

def combine {B q : ℕ} {Y : Fin B → Type*} («λ» : ℝ)
    (children : (j : Fin B) → Channel q (Y j)) : Channel q ((j : Fin B) → Y j) :=
  fun i obs => ∏ j, ∑ k, potts q «λ» i k * children j k (obs j)

def LevelObs (B : ℕ) (Y : Type*) : ℕ → Type _
  | 0 => Y
  | n+1 => Fin B → LevelObs B Y n

instance levelObsFintype (B : ℕ) (Y : Type*) [Fintype Y] :
    (n : ℕ) → Fintype (LevelObs B Y n)
  | 0 => inferInstanceAs (Fintype Y)
  | n+1 =>
      letI : Fintype (LevelObs B Y n) := levelObsFintype B Y n
      inferInstanceAs (Fintype (Fin B → LevelObs B Y n))

def levelChannel (B : ℕ) («λ» : ℝ) {q : ℕ} {Y : Type*} (leaf : Channel q Y) :
    (n : ℕ) → Channel q (LevelObs B Y n)
  | 0 => leaf
  | n+1 => combine (Y := fun _ : Fin B => LevelObs B Y n) «λ»
      (fun _ => levelChannel B «λ» leaf n)

def pairTV {q : ℕ} {Y : Type*} [Fintype Y]
    (E : Channel q Y) (i j : Fin q) : ℝ :=
  (∑ y, |E i y - E j y|) / 2

def SeparatesAtDepths {q : ℕ} {Y : Type*} [Fintype Y] (B : ℕ) («λ» : ℝ)
    (leaf : Channel q Y) : Prop :=
  ∀ i j : Fin q, i ≠ j →
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c ≤ pairTV (levelChannel B «λ» leaf n) i j

def VanishesAtDepths {q : ℕ} {Y : Type*} [Fintype Y] (B : ℕ) («λ» : ℝ)
    (leaf : Channel q Y) : Prop :=
  ∀ (i j : Fin q) (c : ℝ), 0 < c →
    ∃ N : ℕ, ∀ n ≥ N, pairTV (levelChannel B «λ» leaf n) i j < c

def IsCritical (B q : ℕ) («λ» : ℝ) : Prop :=
  2 ≤ B ∧ 2 ≤ q ∧ -(1 / ((q : ℝ) - 1)) ≤ «λ» ∧ «λ» ≤ 1 ∧ (B : ℝ) * «λ»^2 = 1

def PositiveCase (B q : ℕ) («λ» : ℝ) : Prop :=
  5 ≤ q ∨ (q = 4 ∧ «λ» < 0 ∧ 9 ≤ B ∧ B ≤ 24)

def PositiveOutcome (B q : ℕ) («λ» : ℝ) : Prop :=
  (∀ k : ℕ, SeparatesAtDepths B «λ» (potts q («λ»^k))) ∧
  (∀ (ν : Fin q → ℝ), FullSupport ν → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
    SeparatesAtDepths B «λ» (reset ε ν)) ∧
  (∀ e : ℝ, 0 ≤ e → e < 1 → SeparatesAtDepths B «λ» (erasure q e))

def NegativeOutcome (B q : ℕ) («λ» : ℝ) : Prop :=
  (∃ k₀ : ℕ, ∀ k ≥ k₀, VanishesAtDepths B «λ» (potts q («λ»^k))) ∧
  (∀ (ν : Fin q → ℝ), FullSupport ν →
    ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ ε₀ < 1 ∧ ∀ ε : ℝ, ε₀ < ε → ε < 1 →
      VanishesAtDepths B «λ» (reset ε ν)) ∧
  (∃ e₀ : ℝ, 0 ≤ e₀ ∧ e₀ < 1 ∧ ∀ e : ℝ, e₀ < e → e < 1 →
    VanishesAtDepths B «λ» (erasure q e))

def potential (B : ℕ) («λ» x A m : ℝ) : ℝ :=
  let pairs : ℝ := (B.choose 2 : ℝ)
  let kA := 6 * pairs * «λ»^6
  let km := -24 * pairs * «λ»^5
  x + kA / (1 - (B : ℝ) * «λ»^4) * (x / 3) * A
    + km / (1 - «λ») * (x / 3) * m

end CriticalPotts
