import Mathlib

open scoped Classical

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


open scoped BigOperators

namespace TKFStructuralChallenge

open TKFStructural

theorem word_kernel_lower {α : Type} («λ» μ t : ℝ) («hλ» : 0 < «λ»)
    (hμ : «λ» < μ) (ht : 0 < t) (π : α → ℝ) (hπ : ∀ a, 0 < π a)
    (sub : α → α → ℝ) (hsub : ∀ a b, 0 ≤ sub a b) (x y : List α) :
    allDeleted «λ» μ t ^ x.length * immortalWeight (insertContinuation «λ» μ t) π y ≤
      wordKernel «λ» μ t π sub x y := by
  sorry

theorem structural_jensen {Ω : Type} [Countable Ω]
    (old proposed : Ω → ℝ) (obs : Ω → Prop)
    (h0 : ∀ x, 0 < old x) (h1 : ∀ x, 0 < proposed x)
    (hs0 : Summable old) (hs1 : Summable proposed)
    (hZ : 0 < observedMass old obs)
    (hi : Summable (fun x => if obs x then old x * gain old proposed x else 0)) :
    normalizedGain old proposed obs ≤
      Real.log (observedMass proposed obs) - Real.log (observedMass old obs) := by
  sorry

theorem geometric_tail_moment (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (B : ℕ)
    (m : ℝ) (hm : m = meanLen ρ) (c : ℝ) (V : Type) [Fintype V]
    (a g : V → ℝ) :
    (∑' n : ℕ, if B < n then geomMass ρ n *
      (c + ∑ v, a v * (m + ((n : ℝ) - m) * g v)) else 0) =
      ρ ^ (B + 1) * (c + ∑ v, a v * (m + ((B + 1 : ℕ) : ℝ) * g v)) := by
  sorry

theorem stationary_union_bound {Ω V : Type} [Countable Ω] [Fintype V]
    (old : Ω → ℝ) (length : Ω → V → ℕ) (h0 : ∀ x, 0 ≤ old x)
    (c : ℝ) (a : V → ℝ) (hc : 0 ≤ c) (ha : ∀ v, 0 ≤ a v)
    (hS : Summable (fun x => old x * lengthReward length c a x))
    (ρ : ℝ) (corr : V → V → ℝ) (hidden : Finset V) (B : V → ℕ)
    (hTail : ∀ w ∈ hidden, moment old (lengthReward length c a)
      (fun x => B w < length x w) = tailReward ρ c a corr w (B w)) :
    moment old (lengthReward length c a) (outsideBox length hidden B) ≤
      unionReward ρ c a corr hidden B := by
  sorry

theorem certified_gain {Ω : Type} [Countable Ω] (old proposed H : Ω → ℝ)
    (obs box : Ω → Prop) (h0 : ∀ x, 0 < old x) (h1 : ∀ x, 0 < proposed x)
    (hs0 : Summable old) (hs1 : Summable proposed) (hZ : 0 < observedMass old obs)
    (hi : Summable (fun x => if obs x then old x * gain old proposed x else 0))
    (hH : ∀ x, 0 ≤ H x) (hHS : Summable (fun x => old x * H x))
    (hlower : ∀ x, -H x ≤ gain old proposed x)
    (U : ℝ) (hU : moment old H (fun x => ¬ box x) ≤ U)
    (hpositive : U < moment old (gain old proposed) (fun x => obs x ∧ box x)) :
    observedMass old obs < observedMass proposed obs := by
  sorry

theorem length_refinement {Ω : Type} [Countable Ω] (old H : Ω → ℝ)
    (observed lengths inner outer : Ω → Prop)
    (h0 : ∀ x, 0 ≤ old x) (hH : ∀ x, 0 ≤ H x)
    (hHS : Summable (fun x => old x * H x))
    (hdata : ∀ x, observed x → lengths x) (hbox : ∀ x, inner x → outer x)
    (U : ℝ) (hU : moment old H (fun x => ¬ outer x) ≤ U) :
    moment old H (fun x => observed x ∧ ¬ inner x) ≤
      moment old H (fun x => lengths x ∧ outer x) -
      moment old H (fun x => lengths x ∧ inner x) + U := by
  sorry

theorem bridge_scores («λ» μ t «Gλ» Gμ I D Z delta : ℝ) («hλ» : 0 < «λ») (hμ : «λ» < μ)
    (hI : «Gλ» = I / «λ» - Z - t) (hD : Gμ = D / μ - Z) (hdelta : I - D = delta) :
    Z = («λ» * t + «λ» * «Gλ» - μ * Gμ - delta) / (μ - «λ») ∧
    I = «λ» * («Gλ» + Z + t) ∧ D = μ * (Gμ + Z) := by
  sorry

theorem constrained_rate (s : Counts) (hR : 0 < s.loci) (hZ : 0 < s.mortal)
    (hT : 0 ≤ s.immortal) (hA : 0 < s.rootLength + s.insertions)
    (hC : 0 < s.insertions + s.deletions) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ quadratic s r = 0 ∧
      (∀ «λ» μ : ℝ, 0 < «λ» → «λ» < μ →
        rateQ s «λ» μ ≤ rateQ s (r * optimumMu s r) (optimumMu s r) ∧
        (rateQ s «λ» μ = rateQ s (r * optimumMu s r) (optimumMu s r) →
          «λ» = r * optimumMu s r ∧ μ = optimumMu s r)) := by
  sorry

end TKFStructuralChallenge
