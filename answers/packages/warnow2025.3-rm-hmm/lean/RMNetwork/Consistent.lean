module
public import RMNetwork.Identify
public import RMNetwork.Grid
public import RMNetwork.Frequency
public import RMNetwork.Relabel
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

theorem windowConsistent {n r q k : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (hN : N.Valid) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (complete : Exhaustive candidates)
    (fallback : Candidate n) (len : 2^(n-1) ≤ k) :
    Filter.Tendsto (Window.successMass k (q := q) N μ p candidates fallback) Filter.atTop (nhds 1) := by
  have inc : ∃ M ∈ candidates, ∀ w : Word n q k,
      wordLaw M.2 μ p (List.ofFn w) = wordLaw N μ p (List.ofFn w) := by
    obtain ⟨M,hM,iso⟩ := complete.2 r N hN
    exact ⟨M,hM,fun w => word_iso N M.2 hN (complete.1 _ hM) iso μ p (List.ofFn w)⟩
  have ok := window_selects taxa alphabet N μ p params candidates fallback inc
    (fun M hM u v hv hw =>
      (shortIdentifies taxa alphabet N M.2 hN (complete.1 M hM) μ p u v params hv len hw).1)
  obtain ⟨tot,pos⟩ := laws N hN alphabet μ p params
  have hp : 0 < k := lt_of_lt_of_le (by positivity) len
  exact empirical_control N μ p params tot pos hp
    (fun s data => N.Isomorphic (Window.estimate k candidates fallback s data).2) ok

theorem gridConsistent {n r q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (hN : N.Valid) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (complete : Exhaustive candidates)
    (fallback : Candidate n) :
    Filter.Tendsto (successMass (q := q) N μ p candidates fallback) Filter.atTop (nhds 1) := by
  have len : 2^(n-1) ≤ blockLength n := by
    unfold blockLength
    dsimp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  exact windowConsistent taxa alphabet N hN μ p params candidates complete fallback len

end RMNetwork
