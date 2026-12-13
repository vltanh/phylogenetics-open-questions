import Mathlib

open scoped Classical

-- BEGIN SHARED DEFINITIONS
namespace TKFStructural

open Classical
open scoped BigOperators

noncomputable section

def geomMass (ρ : ℝ) (k : ℕ) : ℝ := (1 - ρ) * ρ ^ k

def meanLen (ρ : ℝ) : ℝ := ρ / (1 - ρ)

def allDeleted («λ» μ t : ℝ) : ℝ :=
  (1 - Real.exp ((«λ» - μ) * t)) / (1 - («λ» / μ) * Real.exp ((«λ» - μ) * t))

def insertContinuation («λ» μ t : ℝ) : ℝ := («λ» / μ) * allDeleted «λ» μ t

def residueProduct {α : Type} (π : α → ℝ) (w : List α) : ℝ :=
  (w.map π).prod

def immortalWeight {α : Type} (b : ℝ) (π : α → ℝ) (w : List α) : ℝ :=
  (1 - b) * b ^ w.length * residueProduct π w

def mortalWeight {α : Type} (s b d : ℝ) (π : α → ℝ) (sub : α → α → ℝ)
    (x : α) : List α → ℝ
  | [] => d
  | y :: w =>
    (1 - b) * b ^ w.length * (s * sub x y + (1 - s - d) * π y) * residueProduct π w

def convolve {α : Type} (f g : List α → ℝ) (w : List α) : ℝ :=
  ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i)

def mortalLinks {α : Type} (s b d : ℝ) (π : α → ℝ) (sub : α → α → ℝ) :
    List α → List α → ℝ
  | [] => fun w => if w.length = 0 then 1 else 0
  | x :: w => convolve (mortalWeight s b d π sub x) (mortalLinks s b d π sub w)

def wordKernel {α : Type} («λ» μ t : ℝ) (π : α → ℝ) (sub : α → α → ℝ)
    (x y : List α) : ℝ :=
  convolve (immortalWeight (insertContinuation «λ» μ t) π)
    (mortalLinks (Real.exp (-μ * t)) (insertContinuation «λ» μ t)
      (allDeleted «λ» μ t) π sub x) y

def observedMass {Ω : Type} (p : Ω → ℝ) (observe : Ω → Prop) : ℝ :=
  ∑' x, if observe x then p x else 0

def moment {Ω : Type} (p H : Ω → ℝ) (event : Ω → Prop) : ℝ :=
  ∑' x, if event x then p x * H x else 0

def gain {Ω : Type} (old proposed : Ω → ℝ) (x : Ω) : ℝ :=
  Real.log (proposed x) - Real.log (old x)

def normalizedGain {Ω : Type} (old proposed : Ω → ℝ) (obs : Ω → Prop) : ℝ :=
  moment old (gain old proposed) obs / observedMass old obs

def lengthReward {Ω V : Type} [Fintype V] (length : Ω → V → ℕ)
    (c : ℝ) (a : V → ℝ) (x : Ω) : ℝ :=
  c + ∑ v, a v * (length x v : ℝ)

def outsideBox {Ω V : Type} (length : Ω → V → ℕ)
    (hidden : Finset V) (B : V → ℕ) (x : Ω) : Prop :=
  ∃ v ∈ hidden, B v < length x v

def tailReward {V : Type} [Fintype V] (ρ c : ℝ) (a : V → ℝ)
    (corr : V → V → ℝ) (w : V) (B : ℕ) : ℝ :=
  ρ ^ (B + 1) * (c + ∑ v, a v * (meanLen ρ + ((B + 1 : ℕ) : ℝ) * corr w v))

def unionReward {V : Type} [Fintype V] (ρ c : ℝ) (a : V → ℝ)
    (corr : V → V → ℝ) (hidden : Finset V) (B : V → ℕ) : ℝ :=
  ∑ w ∈ hidden, tailReward ρ c a corr w (B w)

structure Counts where
  loci : ℝ
  rootLength : ℝ
  insertions : ℝ
  deletions : ℝ
  mortal : ℝ
  immortal : ℝ

def rateQ (s : Counts) («λ» μ : ℝ) : ℝ :=
  let r := «λ» / μ
  s.rootLength * Real.log r + s.loci * Real.log (1 - r) +
    s.insertions * Real.log «λ» + s.deletions * Real.log μ -
    «λ» * (s.mortal + s.immortal) - μ * s.mortal

def quadratic (s : Counts) (r : ℝ) : ℝ :=
  let A := s.rootLength + s.insertions
  let C := s.insertions + s.deletions
  let B := s.mortal + s.immortal
  A * s.mortal + (B * (A - C) - s.mortal * (A + s.loci)) * r +
    B * (C - A - s.loci) * r ^ 2

def optimumMu (s : Counts) (r : ℝ) : ℝ :=
  (s.insertions + s.deletions) / (s.mortal + (s.mortal + s.immortal) * r)

end
end TKFStructural
-- END SHARED DEFINITIONS
