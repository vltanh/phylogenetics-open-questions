import Mathlib

/-!
Canonical statements for the finite DNA equal-input model.
This is an uncompiled, mathematically reviewed proof draft.
-/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace KernelCalibration

open scoped BigOperators

abbrev Base := Fin 4
abbrev Word (n : ℕ) := Fin n → Base

def baseSign (a b : Base) : ℝ :=
  if a = 0 then 1
  else if a = 1 then (if b = 0 ∨ b = 2 then 1 else -1)
  else if a = 2 then (if b = 0 ∨ b = 1 then 1 else -1)
  else (if b = 0 ∨ b = 3 then 1 else -1)

def zeroWord (n : ℕ) : Word n := fun _ => 0

def character {n : ℕ} (a x : Word n) : ℝ := ∏ i, baseSign (a i) (x i)

def degree {n : ℕ} (a : Word n) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ 0).card

def mass (n : ℕ) : ℝ := 4 ^ n

def average {n : ℕ} (f : Word n → ℝ) : ℝ := (∑ x, f x) / mass n

def coefficient {n : ℕ} (f : Word n → ℝ) (a : Word n) : ℝ :=
  average (fun x => f x * character a x)

def transition (ρ : ℝ) (a b : Base) : ℝ :=
  if a = b then (1 + 3 * ρ) / 4 else (1 - ρ) / 4

def wordTransition {n : ℕ} (ρ : ℝ) (x y : Word n) : ℝ :=
  ∏ i, transition ρ (x i) (y i)

def noise {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ y, wordTransition ρ x y * f y

def scalarMoment {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) : ℝ :=
  average (fun x => ∑ y, wordTransition ρ x y * (f x - f y) ^ 2)

def energy {n d : ℕ} (f : Word n → Fin d → ℝ) (a : Word n) : ℝ :=
  ∑ z, (coefficient (fun x => f x z) a) ^ 2

def expectedDistance {n d : ℕ} (ρ : ℝ) (f : Word n → Fin d → ℝ) : ℝ :=
  average (fun x => ∑ y, wordTransition ρ x y * ∑ z, (f x z - f y z) ^ 2)

def window {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1)) (x : Word L) : Word k :=
  fun j => x ⟨i.val + j.val, by omega⟩

def embed {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1)) (a : Word k) : Word L :=
  fun j => if hj : i.val ≤ j.val ∧ j.val < i.val + k
    then a ⟨j.val - i.val, by omega⟩ else 0

def profile {L k d : ℕ} (h : k ≤ L) (φ : Word k → Fin d → ℝ)
    (x : Word L) (z : Fin d) : ℝ := ∑ i : Fin (L - k + 1), φ (window h i x) z

def pooled {L k : ℕ} (h : k ≤ L) (θ : Word k → ℝ) (b : Word L) : ℝ :=
  ∑ i : Fin (L - k + 1), ∑ a : Word k, if embed h i a = b then θ a else 0

def spectralWeight {n d : ℕ} (f : Word n → Fin d → ℝ) (r : ℕ) : ℝ :=
  ∑ a : Word n, if degree a = r then energy f a else 0

def curve {k : ℕ} (A : Fin (k + 1) → ℝ) (ρ : ℝ) : ℝ :=
  2 * ∑ r : Fin (k + 1), A r * (1 - ρ ^ r.val)

def intervalPool (N m : ℕ) (c : Fin m → ℝ) (p : ℕ) : ℝ :=
  ∑ j : Fin m, if j.val ≤ p ∧ p < j.val + N then c j else 0

def overlap (N : ℕ) (i j : ℕ) : ℕ := N - (max i j - min i j)

def overlapForm (N m : ℕ) (c : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (overlap N i.val j.val : ℝ) * c i * c j

def baseXor (a b : Base) : Base :=
  ⟨Nat.xor a.val b.val, by fin_cases a <;> fin_cases b <;> decide⟩

def wordXor {n : ℕ} (a b : Word n) : Word n := fun i => baseXor (a i) (b i)

def hamming {n : ℕ} (a b : Word n) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ b i).card

def convolutionFeature {k : ℕ} (g : Word k → ℝ) (w z : Word k) : ℝ :=
  g (wordXor w z)

def convolutionProfile {L k : ℕ} (h : k ≤ L) (g : Word k → ℝ)
    (x : Word L) (z : Word k) : ℝ :=
  ∑ i : Fin (L - k + 1), convolutionFeature g (window h i x) z

def convolutionDistance {L k : ℕ} (h : k ≤ L) (g : Word k → ℝ)
    (x y : Word L) : ℝ :=
  ∑ z : Word k, (convolutionProfile h g x z - convolutionProfile h g y z) ^ 2

def convolutionMoment {L k : ℕ} (h : k ≤ L) (g : Word k → ℝ) (ρ : ℝ) : ℝ :=
  average (fun x => ∑ y, wordTransition ρ x y * convolutionDistance h g x y)

def ball {k : ℕ} (r : ℕ) (w : Word k) : ℝ := if degree w ≤ r then 1 else 0

def ballEigenvalue {k : ℕ} (r : ℕ) (a : Word k) : ℝ :=
  ∑ w : Word k, ball r w * character a w

def mismatchWeight (k r N j : ℕ) : ℝ :=
  (N : ℝ) / mass k * ∑ a : Word k,
    if degree a = j then (ballEigenvalue r a) ^ 2 else 0

def krawtchoukBall (k r j : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (d + 1),
    (-1 : ℝ) ^ s * 3 ^ (d - s) * (j.choose s : ℝ) * ((k - j).choose (d - s) : ℝ)

def refineBracket {k : ℕ} (A : Fin (k+1) → ℝ) (D : ℝ) (b : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (b.1 + b.2) / 2
  if D ≤ curve A mid then (mid, b.2) else (b.1, mid)

def bisect {k : ℕ} (A : Fin (k+1) → ℝ) (D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n+1 => refineBracket A D (bisect A D n)

end KernelCalibration
-- END SHARED DEFINITIONS
