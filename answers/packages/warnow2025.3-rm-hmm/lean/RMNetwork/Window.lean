module
public import RMNetwork.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork.Window
open Finset Filter
open scoped Classical

def maxError (k : ℕ) {n q : ℕ} (M : Candidate n) (μ p : ℝ) (s : ℕ)
    (data : List (Pattern n q)) : ℝ := by
  classical
  exact (Finset.univ : Finset (Word n q k)).toList.foldl
    (fun b w =>
      max b |empirical s k data (List.ofFn w) - wordLaw M.2 μ p (List.ofFn w)|) 0

def stageFits (k : ℕ) {n q : ℕ} (j s : ℕ) (data : List (Pattern n q))
    (M : Candidate n) : Prop :=
  ∃ (u v : Fin (s+1)),
    let μ : ℝ := (u.val : ℝ)/s
    let p : ℝ := (v.val : ℝ)/s
    InStage q j μ p ∧ (maxError k M μ p s data)^4 ≤ 1/(s : ℝ)

def estimate (k : ℕ) {n q : ℕ} (candidates : List (Candidate n))
    (fallback : Candidate n) (s : ℕ) (data : List (Pattern n q)) : Candidate n := by
  classical
  let ordered := stageSchedule s candidates
  exact ((ordered.find? fun e => decide (stageFits k e.1 s data e.2)).map Prod.snd).getD fallback

def successMass (k : ℕ) {n r q : ℕ} (N : Network n r) (μ p : ℝ)
    (candidates : List (Candidate n)) (fallback : Candidate n) (s : ℕ) : ℝ := by
  classical
  exact ∑ w : Word n q (s + k - 1),
    if N.Isomorphic (estimate k candidates fallback s (List.ofFn w)).2 then
      wordLaw N μ p (List.ofFn w)
    else 0

end RMNetwork.Window
