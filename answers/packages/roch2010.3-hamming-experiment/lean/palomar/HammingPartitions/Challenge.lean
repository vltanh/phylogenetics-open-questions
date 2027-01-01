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


open HammingPartitions

namespace HammingPartitionsChallenge

variable {m n k r : ℕ}

theorem hamming_identifies_partitions (x : Alignment n k r)
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hx : good x) : identified x := by
  sorry

theorem local_obstruction (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    ∃ s t : Fin k, ∀ w : Word k r, ∃ w', outside s t w' = outside s t w ∧ ¬ bit (ev v w') := by
  sorry

theorem test_bound (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hs : spread p order γ)
    (i : Fin m) (z : Alignment m k r) (v : Coefficient k r) (hk : 1 ≤ k)
    (hv : ¬ ∀ w, bit (ev v w)) :
    mass p (fun x => history order i.val z x ∧ bit (ev v (x (order i)))) ≤
      (1 - γ) * mass p (history order i.val z) := by
  sorry

theorem orbit_likelihood (p : Alignment n k r → ℝ) (hp : orbitInvariant p)
    (x : Alignment n k r) (hx : identified x) :
    mass p (fun y => hamming x = hamming y) =
      mass (fun _ => 1) (fun y => sameOrbit x y) * p x := by
  sorry

theorem hamming_risk_transfer (n k r : ℕ) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ mass p (fun x => ¬ identified x) := by
  sorry

theorem randomized_span_rigidity (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) :
    mass p (fun x => ¬ good x) ≤ errorBound m k r γ := by
  sorry

theorem hamming_decoder_probability (p : Alignment n k r → ℝ) (hp : law p)
    (order : Fin m → Fin n) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (hs : spread p order γ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    mass p (fun x => ¬ identified x) ≤ errorBound m k r γ := by
  sorry

theorem hamming_experiment (n k r : ℕ) (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ K : Counts n → Alignment n k r → ℝ, kernel K ∧
      ∀ p : Alignment n k r → ℝ, law p → orbitInvariant p →
      ∀ (m : ℕ) (order : Fin m → Fin n) (γ : ℝ), 0 < γ → γ ≤ 1 → spread p order γ →
      ∀ loss : Alignment n k r → ℝ, (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        riskGap p K loss ≤ errorBound m k r γ := by
  sorry

end HammingPartitionsChallenge
