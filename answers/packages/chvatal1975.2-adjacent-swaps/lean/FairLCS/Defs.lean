module
public import Mathlib
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {ι : Type}

abbrev Cube (ι : Type) := ι → Bool

def sgn (x : Cube ι) (i : ι) : ℝ := if x i then 1 else -1

def turn (i : ι) (x : Cube ι) : Cube ι := fun j => if j = i then !(x j) else x j

def neg (x : Cube ι) : Cube ι := fun j => !(x j)

def grad (f : Cube ι → ℝ) (i : ι) (x : Cube ι) :=
  sgn x i * (f x - f (turn i x))

def walsh (s : Finset ι) (x : Cube ι) := ∏ i ∈ s, sgn x i

variable [Fintype ι]

def av (f : Cube ι → ℝ) := (∑ x, f x) / Fintype.card (Cube ι)

def variance (f : Cube ι → ℝ) := av fun x => (f x - av f)^2

def coef (f : Cube ι → ℝ) (s : Finset ι) := av fun x => f x * walsh s x

def row (f : Cube ι → ℝ) (i k : ι) := av fun x => grad f i x * sgn x k

def flat (f : Cube ι → ℝ) (i : ι) := 1 - av (fun x => (grad f i x)^2)

def energy (a : ι → ℝ) := ∑ k, (a k)^2

def gap (f : Cube ι → ℝ) (i : ι) := 1 - energy (row f i)

def LinearSum (a : ι → ℝ) (x : Cube ι) := ∑ i, a i * sgn x i

def Regular (f : Cube ι → ℝ) := ∀ i x, |f x - f (turn i x)| ≤ 1

def Local (f : Cube ι → ℝ) (i j : ι) :=
  i ≠ j ∧ ∀ x, x i = x j → |grad f i x - grad f j x| ≤
    (1 - (grad f i x)^2) + (1 - (grad f j x)^2)

abbrev Pos (n : ℕ) := Bool × Fin n
abbrev Pair (n : ℕ) := Fin n × Fin n

def idx {n : ℕ} (b : Bool) (p : Pair n) := if b then p.2 else p.1

def Valid {n : ℕ} (x : Cube (Pos n)) (s : Finset (Pair n)) :=
  (∀ p ∈ s, x (false, p.1) = x (true, p.2)) ∧
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

def lcs {n : ℕ} (x : Cube (Pos n)) : ℕ :=
  (univ.filter (Valid x)).sup card

def score (n : ℕ) (x : Cube (Pos n)) : ℝ := lcs x

end FairLCS
