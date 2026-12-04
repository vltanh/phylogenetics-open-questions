import Mathlib

open scoped BigOperators

noncomputable section

namespace ThresholdPool

abbrev Candidate (m : ℕ) := Fin m

def score {m : ℕ} (initial : Candidate m → ℝ) (d : Candidate m → Candidate m → ℝ)
    (prefix : List (Candidate m)) (u : Candidate m) : ℝ :=
  prefix.foldl (fun b v => min b (d u v)) (initial u)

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
    (tau : ℝ) (prefix : List (Candidate m)) : Finset (Candidate m) := by
  classical
  exact Finset.univ.filter (fun u => u ∉ prefix ∧ tau ≤ score initial d prefix u)

def eager {m : ℕ} (initial : Candidate m → ℝ) (d : Candidate m → Candidate m → ℝ)
    (tau : ℝ) : ℕ → List (Candidate m) → List (Candidate m)
  | 0, prefix => prefix
  | fuel + 1, prefix =>
    match top (score initial d prefix) (available initial d tau prefix) with
    | none => prefix
    | some u => eager initial d tau fuel (prefix ++ [u])

structure State (m : ℕ) where
  prefix : List (Candidate m)
  live : Finset (Candidate m)
  bounds : Candidate m → ℝ
  stamp : Candidate m → ℕ
  queries : ℕ

def init {m : ℕ} (initial : Candidate m → ℝ) (tau : ℝ) : State m := by
  classical
  exact ⟨[], Finset.univ.filter (fun u => tau ≤ initial u), initial, fun _ => 0, 0⟩

def refine {m : ℕ} (d : Candidate m → Candidate m → ℝ)
    (tau : ℝ) (u : Candidate m) : List (Candidate m) → ℝ → Option ℝ × ℕ
  | [], b => (some b, 0)
  | v :: vs, b =>
    let new := min b (d u v)
    if new < tau then (none, 1)
    else
      let result := refine d tau u vs new
      (result.1, result.2 + 1)

def step {m : ℕ} (d : Candidate m → Candidate m → ℝ) (tau : ℝ)
    (state : State m) : Option (State m) := by
  classical
  exact match top state.bounds state.live with
  | none => none
  | some u =>
    if state.stamp u = state.prefix.length then
      some {state with prefix := state.prefix ++ [u], live := state.live.erase u}
    else
      let result := refine d tau u (state.prefix.drop (state.stamp u)).reverse
        (state.bounds u)
      match result.1 with
      | none => some {state with live := state.live.erase u,
                            queries := state.queries + result.2}
      | some b =>
        some {state with bounds := Function.update state.bounds u b,
                         stamp := Function.update state.stamp u state.prefix.length,
                         queries := state.queries + result.2}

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
