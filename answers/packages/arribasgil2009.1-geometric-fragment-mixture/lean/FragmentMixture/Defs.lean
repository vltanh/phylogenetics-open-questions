module

public import Mathlib

public section

open scoped BigOperators

namespace FragmentMixture

abbrev Kind := Fin 4
abbrev State (K : ℕ) := Unit ⊕ (Fin 3 × Fin K)
abbrev Coord := ℕ × ℕ

def kind {K : ℕ} : State K → Kind
  | .inl _ => 0
  | .inr (a, _) => ⟨a.val + 1, by omega⟩

def displacement (a : Kind) : Coord :=
  if a = 2 then (1, 0) else if a = 3 then (0, 1) else (1, 1)

def predecessor (a : Kind) (x : Coord) : Option Coord :=
  let d := displacement a
  if d.1 ≤ x.1 ∧ d.2 ≤ x.2 then some (x.1 - d.1, x.2 - d.2) else none

structure Parameters (K : ℕ) where
  boundary : Kind → Kind → ℝ
  visits : Kind → ℝ
  slow : ℝ
  fast : Fin K → ℝ
  fraction : Fin K → ℝ

noncomputable def tkfBoundary (birth death time : ℝ) (a b : Kind) : ℝ :=
  let v := birth / death
  let z := Real.exp (-death * time)
  let y := Real.exp (-(death - birth) * time)
  let beta := (1 - y) / (death - birth * y)
  let u := birth * beta
  let d := death * beta / (1 - z)
  let remaining := if a = 2 then d else 1 - u
  if b = 3 then 1 - remaining else remaining *
    (if b = 0 then 1 - v else if b = 1 then v * z else v * (1 - z))

def Parameters.Valid {K : ℕ} (p : Parameters K) : Prop :=
  (∀ a b, 0 ≤ p.boundary a b) ∧ (∀ a, ∑ b, p.boundary a b = 1) ∧
  (∀ a, 0 ≤ p.visits a) ∧ (∑ a, p.visits a) = 1 ∧
  (∀ b, ∑ a, p.visits a * p.boundary a b = p.visits b) ∧
  0 ≤ p.slow ∧ p.slow < 1 ∧ (∀ j, 0 ≤ p.fast j ∧ p.fast j < 1) ∧
  (∀ j, 0 < p.fraction j) ∧ (∑ j, p.fraction j) = 1

noncomputable def continuation {K : ℕ} (p : Parameters K) : State K → ℝ
  | .inl _ => p.slow
  | .inr (_, j) => p.fast j

noncomputable def entry {K : ℕ} (p : Parameters K) : State K → ℝ
  | .inl _ => 1
  | .inr (_, j) => p.fraction j

noncomputable def stop {K : ℕ} (p : Parameters K) (s : State K) : ℝ := 1 - continuation p s

noncomputable def transition {K : ℕ} (p : Parameters K) (s t : State K) : ℝ :=
  (if s = t then continuation p s else 0) + stop p s * p.boundary (kind s) (kind t) * entry p t

noncomputable def normalizer {K : ℕ} (p : Parameters K) : ℝ :=
  ∑ s : State K, p.visits (kind s) * entry p s / stop p s

noncomputable def stationary {K : ℕ} (p : Parameters K) (s : State K) : ℝ :=
  p.visits (kind s) * entry p s / (stop p s * normalizer p)

abbrev Grid (K : ℕ) := Coord → State K → ℝ
abbrev Emissions := Kind → Coord → ℝ

noncomputable def exits {K : ℕ} (p : Parameters K) (F : Grid K) (x : Coord) (a : Kind) : ℝ :=
  ∑ s : State K, if kind s = a then F x s * stop p s else 0

noncomputable def denseStep {K : ℕ} (p : Parameters K) (emit : Emissions)
    (prev : Grid K) (x : Coord) (s : State K) : ℝ :=
  match predecessor (kind s) x with
  | none => 0
  | some y => emit (kind s) x *
    (if y = (0, 0) then stationary p s else ∑ t, prev y t * transition p t s)

noncomputable def compressedStep {K : ℕ} (p : Parameters K) (emit : Emissions)
    (prev : Grid K) (x : Coord) (s : State K) : ℝ :=
  match predecessor (kind s) x with
  | none => 0
  | some y => emit (kind s) x *
    (if y = (0, 0) then stationary p s else
      continuation p s * prev y s + entry p s * ∑ a, exits p prev y a * p.boundary a (kind s))

noncomputable def forward {K : ℕ} (p : Parameters K) (emit : Emissions) (compressed : Bool) :
    ℕ → Grid K
  | 0 => fun _ _ => 0
  | n + 1 =>
    if compressed then compressedStep p emit (forward p emit compressed n)
    else denseStep p emit (forward p emit compressed n)

noncomputable def likelihood {K : ℕ} (p : Parameters K) (emit : Emissions)
    (compressed : Bool) (x : Coord) : ℝ :=
  if x = (0, 0) then 1 else ∑ s, forward p emit compressed (x.1 + x.2) x s

noncomputable def suffixTotals {K : ℕ} (p : Parameters K) (future : State K → ℝ) (b : Kind) : ℝ :=
  ∑ s, if kind s = b then entry p s * future s else 0

noncomputable def denseBoundaryCount {K : ℕ} (p : Parameters K) (forwardAt future : State K → ℝ)
    (a b : Kind) : ℝ :=
  ∑ s : State K, ∑ t : State K,
    if kind s = a ∧ kind t = b then
      forwardAt s * stop p s * p.boundary a b * entry p t * future t else 0

noncomputable def compressedBoundaryCount {K : ℕ} (p : Parameters K) (forwardAt future : State K → ℝ)
    (a b : Kind) : ℝ :=
  (∑ s : State K, if kind s = a then forwardAt s * stop p s else 0) *
    p.boundary a b * suffixTotals p future b

noncomputable def expectedGain {T : Type} [Fintype T] (old new : T → ℝ) : ℝ :=
  ∑ root, (old root / ∑ u, old u) * (Real.log (new root) - Real.log (old root))

noncomputable def mixtureMoment {K : ℕ} (node weight : Fin K → ℝ) (j : ℕ) : ℝ :=
  ∑ i, weight i * (node i) ^ j

noncomputable def betaBiasedMoment (alpha gamma : ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ Finset.range j, (alpha + k) / (alpha + gamma - 1 + k)

noncomputable def freshWeights {K : ℕ} (node weight : Fin K → ℝ) (bias : ℝ) : Fin K → ℝ :=
  fun j => weight j * (1 - node j) / bias

inductive RunEdge where
  | initialCensored | initialExited | freshCensored | freshExited
  deriving DecidableEq

def RunEdge.degree : RunEdge → ℕ
  | .initialCensored => 0
  | .initialExited | .freshCensored => 1
  | .freshExited => 2

structure Run where
  edge : RunEdge
  earlierLetters : ℕ

noncomputable def momentRun (moment : ℕ → ℝ) (bias : ℝ) (run : Run) : ℝ :=
  let j := run.earlierLetters
  (match run.edge.degree with
   | 0 => moment j
   | 1 => moment j - moment (j + 1)
   | _ => moment j - 2 * moment (j + 1) + moment (j + 2)) / bias

noncomputable def runTerm {K : ℕ} (node weight : Fin K → ℝ) (bias : ℝ) (run : Run) : ℝ :=
  (∑ j : Fin K, weight j * node j ^ run.earlierLetters * (1 - node j) ^ run.edge.degree) / bias

end FragmentMixture
