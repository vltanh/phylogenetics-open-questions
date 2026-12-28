module

public import Mathlib

@[expose] public section

open scoped BigOperators Matrix

namespace SpeedRegions

abbrev Fragment := Fin 4
abbrev Coord := ℕ × ℕ
abbrev State (k : ℕ) := Fin k × Fragment

structure Parameters (k : ℕ) where
  outer : Fin k → Fin k → ℝ
  regionWeights : Fin k → ℝ
  boundary : Fin k → Fragment → Fragment → ℝ
  continueP : State k → ℝ

def Parameters.Valid {k : ℕ} (p : Parameters k) : Prop :=
  (∀ i j, 0 ≤ p.outer i j) ∧ (∀ i, ∑ j, p.outer i j = 1) ∧
  (∀ i, 0 ≤ p.regionWeights i) ∧ (∑ i, p.regionWeights i) = 1 ∧
  (∀ j, ∑ i, p.regionWeights i * p.outer i j = p.regionWeights j) ∧
  (∀ i a b, 0 ≤ p.boundary i a b) ∧ (∀ i a, ∑ b, p.boundary i a b = 1) ∧
  (∀ i a, 0 < p.boundary i a 0) ∧
  (∀ s, 0 ≤ p.continueP s ∧ p.continueP s < 1)

noncomputable def tkfBoundary (birth death time : ℝ) (a b : Fragment) : ℝ :=
  let v := birth / death
  let z := Real.exp (-death * time)
  let y := Real.exp (-(death - birth) * time)
  let beta := (1 - y) / (death - birth * y)
  let remain := if a = 2 then death * beta / (1 - z) else 1 - birth * beta
  if b = 3 then 1 - remain else remain *
    (if b = 0 then 1 - v else if b = 1 then v * z else v * (1 - z))

noncomputable def stop {k : ℕ} (p : Parameters k) (s : State k) : ℝ := 1 - p.continueP s

noncomputable def transition {k : ℕ} (p : Parameters k) (s t : State k) : ℝ :=
  (if s = t then p.continueP s else 0) + stop p s *
    if t.2 = 0 then p.boundary s.1 s.2 0 * p.outer s.1 t.1
    else if s.1 = t.1 then p.boundary s.1 s.2 t.2 else 0

def Visits {k : ℕ} (p : Parameters k) (v : State k → ℝ) : Prop :=
  (∀ s, 0 ≤ v s) ∧ (∀ i, v (i, 0) = 1) ∧
  (∀ i b, b ≠ 0 → v (i, b) = ∑ a, v (i, a) * p.boundary i a b)

noncomputable def normalizer {k : ℕ} (p : Parameters k) (v : State k → ℝ) : ℝ :=
  ∑ s : State k, p.regionWeights s.1 * v s / stop p s

noncomputable def stationary {k : ℕ} (p : Parameters k) (v : State k → ℝ) (s : State k) : ℝ :=
  p.regionWeights s.1 * v s / (stop p s * normalizer p v)

abbrev Grid (k : ℕ) := Coord → State k → ℝ

def predecessor (kind : Fragment) (x : Coord) : Option Coord :=
  let d : Coord := if kind = 2 then (1, 0) else if kind = 3 then (0, 1) else (1, 1)
  if d.1 ≤ x.1 ∧ d.2 ≤ x.2 then some (x.1 - d.1, x.2 - d.2) else none

noncomputable def localExit {k : ℕ} (p : Parameters k) (values : State k → ℝ)
    (i : Fin k) (b : Fragment) : ℝ :=
  ∑ a : Fragment, values (i, a) * stop p (i, a) * p.boundary i a b

noncomputable def compressedArrival {k : ℕ} (p : Parameters k) (values : State k → ℝ)
    (s : State k) : ℝ :=
  p.continueP s * values s + if s.2 = 0 then ∑ i, localExit p values i 0 * p.outer i s.1
    else localExit p values s.1 s.2

noncomputable def denseArrival {k : ℕ} (p : Parameters k) (values : State k → ℝ)
    (s : State k) : ℝ := ∑ t : State k, values t * transition p t s

noncomputable def forwardStep {k : ℕ} (p : Parameters k) (v : State k → ℝ)
    (emit : Grid k) (compressed : Bool) (past : Grid k) (x : Coord) (s : State k) : ℝ :=
  match predecessor s.2 x with
  | none => 0
  | some y => emit x s * (if y = (0, 0) then stationary p v s
                          else if compressed then compressedArrival p (past y) s
                          else denseArrival p (past y) s)

noncomputable def forward {k : ℕ} (p : Parameters k) (v : State k → ℝ)
    (emit : Grid k) (compressed : Bool) : ℕ → Grid k
  | 0 => fun _ _ => 0
  | n + 1 => forwardStep p v emit compressed (forward p v emit compressed n)

noncomputable def likelihood {k : ℕ} (p : Parameters k) (v : State k → ℝ)
    (emit : Grid k) (compressed : Bool) (x : Coord) : ℝ :=
  if x = (0, 0) then 1 else ∑ s, forward p v emit compressed (x.1 + x.2) x s

noncomputable def redraw {k : ℕ} (rho : Fin k → ℝ) (eta : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => (if i = j then 1 - eta else 0) + eta * rho j

noncomputable def successMoment {k : ℕ} (rho probability : Fin k → ℝ)
    (outer : Matrix (Fin k) (Fin k) ℝ) (n : ℕ) : ℝ :=
  let move : Matrix (Fin k) (Fin k) ℝ := fun i j => outer i j * probability j
  ∑ i, ∑ j, rho i * probability i * (move ^ n) i j

noncomputable def Hankel (k : ℕ) (sequence : ℕ → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b => sequence (a.val + b.val)

def Weights {k : ℕ} (rho : Fin k → ℝ) : Prop := (∀ i, 0 < rho i) ∧ (∑ i, rho i) = 1

def Speeds {k : ℕ} (probability : Fin k → ℝ) : Prop :=
  (∀ i, 0 < probability i ∧ probability i < 1) ∧ Function.Injective probability

noncomputable def transformedMoment {k : ℕ} (rho probability : Fin k → ℝ)
    (eta : ℝ) (n : ℕ) : ℝ :=
  ∑ i, rho i * probability i * ((1 - eta) * probability i) ^ n

end SpeedRegions
