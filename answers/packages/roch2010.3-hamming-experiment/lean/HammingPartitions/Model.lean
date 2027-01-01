module

public import Mathlib

/-! Finite experiments on words. A witness to spread is an order of some of the
observations. Neither the observed matrix nor the simulation kernel includes this order. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Classical

variable {m n k r : ℕ}

abbrev Word (k r : ℕ) := Fin k → Fin r
abbrev Alignment (n k r : ℕ) := Fin n → Word k r
abbrev Counts (n : ℕ) := Fin n → Fin n → ℕ
abbrev Coefficient (k r : ℕ) := (Fin k × Fin r) → ℝ

def hamming (x : Alignment n k r) : Counts n :=
  fun i j => (Finset.univ.filter fun t => x i t ≠ x j t).card

def sameOrbit (x y : Alignment n k r) : Prop :=
  ∃ sites : Fin k ≃ Fin k, ∃ relabel : Fin k → (Fin r ≃ Fin r),
    ∀ i t, y i t = relabel t (x i (sites t))

def identified (x : Alignment n k r) : Prop :=
  ∀ y, hamming x = hamming y → sameOrbit x y

def orbitInvariant (p : Alignment n k r → ℝ) : Prop :=
  ∀ x y, sameOrbit x y → p x = p y

def ev (v : Coefficient k r) (w : Word k r) : ℝ := ∑ t, v (t, w t)

def bit (a : ℝ) : Prop := a = 0 ∨ a = 1

def good (x : Alignment n k r) : Prop :=
  ∀ v, (∀ i, bit (ev v (x i))) → ∀ w, bit (ev v w)

def mass {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (C : Ω → Prop) : ℝ :=
  ∑ x, if C x then p x else 0

def law {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def history (order : Fin m → Fin n) (i : ℕ) (z : Alignment m k r)
    (x : Alignment n k r) : Prop := ∀ j : Fin m, j.val < i → x (order j) = z j

def outside (s t : Fin k) (w : Word k r) : Fin k → Option (Fin r) :=
  fun u => if u = s ∨ u = t then none else some (w u)

/-- Every completion at the selected positions, conditional on the history and
the complementary positions, has probability at least γ. -/
def spread (p : Alignment n k r → ℝ) (order : Fin m → Fin n) (γ : ℝ) : Prop :=
  ∀ (i : Fin m) (z : Alignment m k r) (s t : Fin k) (w : Word k r),
    γ * mass p (fun x => history order i.val z x ∧
      outside s t (x (order i)) = outside s t w) ≤
      mass p (fun x => history order i.val z x ∧ x (order i) = w)

def errorBound (m k r : ℕ) (γ : ℝ) : ℝ :=
  (4 / γ) ^ (k * r) * (1 - γ / 2) ^ m

def kernel (K : Counts n → Alignment n k r → ℝ) : Prop := ∀ h, law (K h)

def riskGap (p : Alignment n k r → ℝ) (K : Counts n → Alignment n k r → ℝ)
    (loss : Alignment n k r → ℝ) : ℝ :=
  |(∑ x, p x * (∑ y, K (hamming x) y * loss y)) - (∑ x, p x * loss x)|

end HammingPartitions
