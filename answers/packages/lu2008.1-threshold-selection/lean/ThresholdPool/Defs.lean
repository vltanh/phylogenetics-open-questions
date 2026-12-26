import Mathlib

open scoped BigOperators

noncomputable section

namespace ThresholdPool

abbrev Candidate (m : ℕ) := Fin m

def score {m : ℕ} (initial : Candidate m → ℝ) (d : Candidate m → Candidate m → ℝ)
    (pivots : List (Candidate m)) (u : Candidate m) : ℝ :=
  pivots.foldl (fun b v => min b (d u v)) (initial u)

def precedes {m : ℕ} (values : Candidate m → ℝ) (u v : Candidate m) : Prop :=
  values v < values u ∨ (values u = values v ∧ u ≤ v)

def top {m : ℕ} (values : Candidate m → ℝ) (pool : Finset (Candidate m)) :
    Option (Candidate m) := by
  classical
  exact pool.toList.foldl (fun acc u =>
    match acc with
    | none => some u
    | some v => if precedes values u v then some u else some v) none

def available {m : ℕ} (initial : Candidate m → ℝ) (d : Candidate m → Candidate m → ℝ)
    (tau : ℝ) (pivots : List (Candidate m)) : Finset (Candidate m) := by
  classical
  exact Finset.univ.filter (fun u => u ∉ pivots ∧ tau ≤ score initial d pivots u)

def eager {m : ℕ} (initial : Candidate m → ℝ) (d : Candidate m → Candidate m → ℝ)
    (tau : ℝ) : ℕ → List (Candidate m) → List (Candidate m)
  | 0, pivots => pivots
  | fuel + 1, pivots =>
    match top (score initial d pivots) (available initial d tau pivots) with
    | none => pivots
    | some u => eager initial d tau fuel (pivots ++ [u])

structure State (m : ℕ) where
  pivots : List (Candidate m)
  live : Finset (Candidate m)
  bounds : Candidate m → ℝ
  stamp : Candidate m → ℕ
  queries : ℕ

def init {m : ℕ} (initial : Candidate m → ℝ) (tau : ℝ) : State m := by
  classical
  exact ⟨[], Finset.univ.filter (fun u => tau ≤ initial u), initial, fun _ => 0, 0⟩

def refineScore {m : ℕ} (d : Candidate m → Candidate m → ℝ)
    (tau : ℝ) (u : Candidate m) : List (Candidate m) → ℝ → Option ℝ × ℕ
  | [], b => (some b, 0)
  | v :: vs, b =>
    let new := min b (d u v)
    if new < tau then (none, 1)
    else
      let result := refineScore d tau u vs new
      (result.1, result.2 + 1)

def step {m : ℕ} (d : Candidate m → Candidate m → ℝ) (tau : ℝ)
    (state : State m) : Option (State m) := by
  classical
  exact match top state.bounds state.live with
  | none => none
  | some u =>
    if state.stamp u = state.pivots.length then
      some {state with pivots := state.pivots ++ [u], live := state.live.erase u}
    else
      let result := refineScore d tau u (state.pivots.drop (state.stamp u)).reverse
        (state.bounds u)
      match result.1 with
      | none =>
        some { state with
          live := state.live.erase u
          queries := state.queries + result.2 }
      | some b =>
        some { state with
          bounds := Function.update state.bounds u b
          stamp := Function.update state.stamp u state.pivots.length
          queries := state.queries + result.2 }

def run {m : ℕ} (d : Candidate m → Candidate m → ℝ) (tau : ℝ) :
    ℕ → State m → State m
  | 0, state => state
  | fuel + 1, state =>
    match step d tau state with
    | none => state
    | some next => run d tau fuel next

def pairBound (m k : ℕ) : ℕ := k * (m-k) + k.choose 2

def covers {m : ℕ} (initial : Candidate m → ℝ) (d : Candidate m → Candidate m → ℝ)
    (tau : ℝ) (chosen : Finset (Candidate m)) : Prop :=
  ∀ u : Candidate m, tau ≤ initial u →
    ∃ v ∈ chosen, u = v ∨ d u v < tau

def changePair {m : ℕ} (d : Candidate m → Candidate m → ℝ)
    (x y : Candidate m) (value : ℝ) (u v : Candidate m) : ℝ :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then value else d u v

end ThresholdPool
