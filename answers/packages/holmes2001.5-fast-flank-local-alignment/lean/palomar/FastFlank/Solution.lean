module

public import FastFlank.Main

/-! These wrappers delegate to the unfinished library proofs. -/

@[expose] public section

namespace FastFlankChallenge

open FastFlank
open scoped BigOperators

/-- Theorem 1, equation (1) and joint boundary weights. -/
theorem splitLikelihood
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid)
    (w : LeafWords A k) :
    rawMass t m w = ∑ a : Prefix w, ∑ b : Prefix w, splitWeight t m w a b := by
  exact FastFlank.splitLikelihood t m ht hm w

/-- Theorem 1, finite three-copy machine and core boundary posteriors. -/
theorem connectorMarginals
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    ∃ h : ZonedHMM A k, h.Ordered ∧
      ∀ w : LeafWords A k, h.rawPathMass w = rawMass t m w ∧
        (∀ a b : Prefix w, h.splitPathMass w a b = splitWeight t m w a b) ∧
        (0 < rawMass t m w →
          (∀ a : Prefix w,
            (∑ b : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ b : Prefix w, splitWeight t m w a b) / rawMass t m w) ∧
          (∀ b : Prefix w,
            (∑ a : Prefix w, h.splitPathMass w a b) / h.rawPathMass w =
              (∑ a : Prefix w, splitWeight t m w a b) / rawMass t m w)) := by
  exact FastFlank.connectorMarginals t m ht hm

/-- Theorem 2, segmented, unsegmented and boundary-marked total variation. -/
theorem independenceBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    let bound := flankBound t (m.params 0) (m.clock 0) +
      flankBound t (m.params 2) (m.clock 2)
    tv (segmentedMass t m) (localSegmentedMass t m) ≤ bound ∧
      tv (rawMass t m) (rawLocalMass t m) ≤ bound ∧
      tv (pushforward withBoundary (segmentedMass t m))
        (pushforward withBoundary (localSegmentedMass t m)) ≤ bound ∧
      bound ≤ 2 * (flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2)) := by
  exact FastFlank.independenceBound t m ht hm

/-- Theorem 2, probability of a pendant edge retaining a mortal family. -/
theorem inheritedFlankProbability
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (m : Zones A) (ht : t.Valid) (hm : m.Valid) :
    1 - cleanZoneProbability t (m.params 0) (m.clock 0) *
        cleanZoneProbability t (m.params 2) (m.clock 2) ≤
      flankFirstMomentBound t (m.params 0) (m.clock 0) +
        flankFirstMomentBound t (m.params 2) (m.clock 2) := by
  exact FastFlank.inheritedFlankProbability t m ht hm

/-- Lemma 1, stationary pair length generating function. -/
theorem pairLengthPGF
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c u v : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    lengthPGF (pairMass i j (zoneMass t p c)) u v =
      (1-rho p)^2 / ((1-rho p*u)*(1-rho p*v) -
        rho p * decay p (c*t.distance i j)*(1-u)*(1-v)) := by
  exact FastFlank.pairLengthPGF t p c u v i j ht hp hc hij hu hv

/-- Theorem 3, explicit lower bound on the distance to independence. -/
theorem pairDependenceBound
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℝ) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hc : 0 < c) (hij : i ≠ j) :
    dependenceBound (rho p) (decay p (c*t.distance i j)) ≤
      tv (pairMass i j (zoneMass t p c)) (productWords (stationary p) (stationary p)) := by
  exact FastFlank.pairDependenceBound t p c i j ht hp hc hij

/-- Theorem 3, exact asymptotic growth scale of the fast clock. -/
theorem longFlankCriterion
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (c : ℕ → ℝ)
    (ht : t.Valid) (hp : p.Valid) (hc : ∀ n, 0 < c n) :
    Filter.Tendsto (fun n : ℕ =>
      let pₙ := setMean p (n : ℝ)
      tv (zoneMass t pₙ (c n)) (independentZone pₙ)) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (fun n : ℕ => c n / ((n : ℝ) + 1)) Filter.atTop Filter.atTop := by
  exact FastFlank.longFlankCriterion t p c ht hp hc

/-- Theorem 3, sufficient finite fast clock for a fixed tolerance. -/
theorem fastClockTolerance
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (n d c e : ℝ)
    (ht : t.Valid) (hp : p.Valid) (hn : 0 < n)
    (hd : 0 < d) (hpendant : ∀ i, d ≤ t.pendant i)
    (he₀ : 0 < e) (he₁ : e < 1)
    (hc : (n+1) * Real.log (2 * (k : ℝ) / e) / d ≤ c) :
    tv (zoneMass t (setMean p n) c) (independentZone (setMean p n)) ≤ e := by
  exact FastFlank.fastClockTolerance t p n d c e ht hp hn hd hpendant he₀ he₁ hc

/-- Theorem 4, substring discrimination and asymptotic flank independence. -/
theorem observableSeparation
    {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
    (t : Tree k) (p : Parameters A) (i j : Fin k)
    (ht : t.Valid) (hp : p.Valid) (hij : i ≠ j)
    (hletters : ∃ a b : A, a ≠ b ∧ 0 < p.pi a ∧ 0 < p.pi b) :
    Filter.Tendsto (fun n : ℕ =>
      substringMass (threshold p n) (pairMass i j (rawMass t (growingZones p n))))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n : ℕ =>
      let pm := rawMass t (growingZones p n)
      substringMass (threshold p n) (productWords (wordMarginal i pm) (wordMarginal j pm)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ =>
      let q := setMean p (growingN n)
      let f := zoneMass t q (growingFastClock n)
      let g := independentZone q
      tv (fun x : LeafWords A k × LeafWords A k => f x.1 * f x.2)
        (fun x : LeafWords A k × LeafWords A k => g x.1 * g x.2))
      Filter.atTop (nhds 0) := by
  exact FastFlank.observableSeparation t p i j ht hp hij hletters

end FastFlankChallenge
