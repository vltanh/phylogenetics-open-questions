import Mathlib

open scoped BigOperators

namespace BoundaryPosterior

abbrev Point := ℕ × ℕ

inductive Move where
  | both
  | left
  | right
  deriving DecidableEq

def displacement : Move → Point
  | .both => (1, 1)
  | .left => (1, 0)
  | .right => (0, 1)

def inside (n m : ℕ) (p : Point) : Prop := p.1 ≤ n ∧ p.2 ≤ m

def grid (n m : ℕ) : Finset Point :=
  (Finset.range (n + 1)).product (Finset.range (m + 1))

structure CoreModel (S : Type) where
  move : S → Move
  matchState : S
  uniqueMatch : ∀ k, move k = Move.both ↔ k = matchState
  startWeight : S → ℝ
  stopWeight : S → ℝ
  transition : S → S → ℝ
  matchEmission : Point → ℝ
  start_nonneg : ∀ k, 0 ≤ startWeight k
  stop_nonneg : ∀ k, 0 ≤ stopWeight k
  transition_nonneg : ∀ k h, 0 ≤ transition k h
  emission_nonneg : ∀ p, 0 ≤ matchEmission p

structure Boundaries where
  start : Point → Bool
  stop : Point → Bool

def globalBounds (n m : ℕ) : Boundaries :=
  ⟨fun p => decide (p = (0, 0)), fun p => decide (p = (n, m))⟩

def localBounds : Boundaries := ⟨fun _ => true, fun _ => true⟩

variable {S : Type}

def step (model : CoreModel S) (p : Point) (k : S) : Point :=
  let (x, y) := displacement (model.move k)
  (p.1 + x, p.2 + y)

def before (model : CoreModel S) (p : Point) (k : S) : Point :=
  let (x, y) := displacement (model.move k)
  (p.1 - x, p.2 - y)

def canEnd (model : CoreModel S) (n m : ℕ) (p : Point) (k : S) : Prop :=
  let (x, y) := displacement (model.move k)
  inside n m p ∧ x ≤ p.1 ∧ y ≤ p.2

noncomputable def emit (model : CoreModel S) (n m : ℕ) (p : Point) (k : S) : ℝ := by
  classical
  exact if canEnd model n m p k then
    (if model.move k = Move.both then model.matchEmission p else 1)
    else 0

noncomputable def start (model : CoreModel S) (bound : Boundaries) (p : Point) (k : S) : ℝ :=
  if bound.start p then model.startWeight k else 0

noncomputable def stop (model : CoreModel S) (bound : Boundaries) (p : Point) (k : S) : ℝ :=
  if bound.stop p then model.stopWeight k else 0

def endpoint (model : CoreModel S) (p : Point) : List S → Point
  | [] => p
  | k :: more => endpoint model (step model p k) more

def visits (model : CoreModel S) (p target : Point) (chosen : S) : List S → Prop
  | [] => False
  | k :: more =>
    let q := step model p k
    (q = target ∧ k = chosen) ∨ visits model q target chosen more

noncomputable def suffixWeight (model : CoreModel S) (bound : Boundaries)
    (n m : ℕ) (p : Point) (prev : S) : List S → ℝ
  | [] => stop model bound p prev
  | k :: more =>
    let q := step model p k
    model.transition prev k * emit model n m q k * suffixWeight model bound n m q k more

noncomputable def historyMass (model : CoreModel S) (bound : Boundaries)
    (n m : ℕ) (p : Point) : List S → ℝ
  | [] => 0
  | k :: more =>
    let q := step model p k
    start model bound p k * emit model n m q k * suffixWeight model bound n m q k more

noncomputable def prefixTail (model : CoreModel S)
    (n m : ℕ) (p target : Point) (prev chosen : S) : List S → ℝ
  | [] => by
    classical
    exact if p = target ∧ prev = chosen then 1 else 0
  | k :: more =>
    let q := step model p k
    model.transition prev k * emit model n m q k *
      prefixTail model n m q target k chosen more

noncomputable def prefixWeight (model : CoreModel S) (bound : Boundaries)
    (n m : ℕ) (p target : Point) (chosen : S) : List S → ℝ
  | [] => 0
  | k :: more =>
    let q := step model p k
    start model bound p k * emit model n m q k *
      prefixTail model n m q target k chosen more

variable [Fintype S] [DecidableEq S]

def listsOfLength : ℕ → Finset (List S)
  | 0 => {[]}
  | length + 1 => Finset.univ.biUnion (fun k => (listsOfLength length).image (List.cons k))

def paths (n m : ℕ) : Finset (List S) :=
  (Finset.range (n + m + 1)).biUnion (fun length => listsOfLength length)

noncomputable def forward (model : CoreModel S) (bound : Boundaries) (n m : ℕ)
    (target : Point) (chosen : S) : ℝ :=
  ∑ p ∈ grid n m, ∑ path ∈ paths n m, prefixWeight model bound n m p target chosen path

noncomputable def backward (model : CoreModel S) (bound : Boundaries) (n m : ℕ)
    (p : Point) (prev : S) : ℝ :=
  ∑ path ∈ paths n m, suffixWeight model bound n m p prev path

noncomputable def normalizer (model : CoreModel S) (bound : Boundaries) (n m : ℕ) : ℝ :=
  ∑ p ∈ grid n m, ∑ path ∈ paths n m, historyMass model bound n m p path

noncomputable def matchedMass (model : CoreModel S) (bound : Boundaries)
    (n m : ℕ) (target : Point) : ℝ := by
  classical
  exact ∑ p ∈ grid n m, ∑ path ∈ paths n m,
    if visits model p target model.matchState path then historyMass model bound n m p path else 0

end BoundaryPosterior
