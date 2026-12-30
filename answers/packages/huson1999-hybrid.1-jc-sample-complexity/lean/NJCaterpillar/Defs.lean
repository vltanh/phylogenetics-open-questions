import Mathlib

/-! JC observations and the finite caterpillar geometry for huson1999-hybrid.1. -/

open scoped BigOperators

namespace NJCaterpillar

noncomputable section

abbrev State := Fin 4

def reset (ρ : ℝ) (x y : State) : ℝ :=
  ρ * (if x = y then 1 else 0) + (1 - ρ) / 4

def expectation {X : Type} [Fintype X] (mass f : X → ℝ) : ℝ :=
  ∑ x, mass x * f x

def variance {X : Type} [Fintype X] (mass f : X → ℝ) : ℝ :=
  expectation mass (fun x => (f x - expectation mass f) ^ 2)

def resetOutput (ρ : ℝ) (mass : State → ℝ) (y : State) : ℝ :=
  ∑ x, mass x * reset ρ x y

def resetCovariance (ρ : ℝ) (mass f g : State → ℝ) : ℝ :=
  (∑ x, ∑ y, mass x * reset ρ x y * f x * g y) -
    expectation mass f * expectation (resetOutput ρ mass) g

def floorDistance (a : ℝ) (sites : ℕ) (correlation : ℝ) : ℝ :=
  -Real.log (max correlation (Real.rpow (sites : ℝ) (-a)))

def position {n : ℕ} (i : Fin n) : ℕ := min (i.val - 1) (n - 3)

def pendant {n : ℕ} (i : Fin n) : ℕ :=
  if i.val < 2 ∨ n - 2 ≤ i.val then 3 else 1

def trueDistance {n : ℕ} (i j : Fin n) : ℕ :=
  if i = j then 0 else pendant i + pendant j +
    (position i - position j) + (position j - position i)

def rowTerm {n : ℕ} (d : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ((∑ k, d i k) + ∑ k, d j k) / ((n : ℝ) - 2)

def njScore {n : ℕ} (d : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  d i j - rowTerm d i j

def leftWitnessIndex {n : ℕ} (i : Fin n) : Prop := i.val ≤ 3


abbrev Alignment (n L : ℕ) := Fin n → Fin L → State

def matchFraction {n L : ℕ} (leaves : Alignment n L) (i j : Fin n) : ℝ :=
  (∑ s, if leaves i s = leaves j s then (1 : ℝ) else 0) / (L : ℝ)

def observedDistance {n L : ℕ} (a : ℝ) (leaves : Alignment n L) (i j : Fin n) : ℝ :=
  if i = j then 0 else floorDistance a L ((4 * matchFraction leaves i j - 1) / 3)

def cherry {n : ℕ} (i j : Fin n) : Prop :=
  i ≠ j ∧ position i = position j

/-- For n ≥ 8, the final two dummy spine vertices have no observed leaves.
The two extra transition probabilities sum to one when they are marginalized. -/
def jcLeafMass {n L : ℕ} (leaves : Alignment n L) : ℝ :=
  ∑ ancestor : Alignment n L,
    ∏ s : Fin L,
      ((1 / 4 : ℝ) *
        (∏ v : Fin n, ∏ w : Fin n,
          if w.val = v.val + 1 then
            reset (Real.exp (-1)) (ancestor v s) (ancestor w s)
          else 1) *
        (∏ i : Fin n, ∏ w : Fin n,
          if w.val = position i then
            reset (Real.exp (-(pendant i : ℝ))) (ancestor w s) (leaves i s)
          else 1))

def wrongFirst {n L : ℕ} (a : ℝ) (leaves : Alignment n L) : Prop :=
  let d := observedDistance a leaves
  ∀ i j, cherry i j → ∃ k l, k ≠ l ∧ njScore d k l < njScore d i j

def wrongFirstMass (n L : ℕ) (a : ℝ) : ℝ := by
  classical
  exact ∑ leaves : Alignment n L, if wrongFirst a leaves then jcLeafMass leaves else 0

end

end NJCaterpillar
