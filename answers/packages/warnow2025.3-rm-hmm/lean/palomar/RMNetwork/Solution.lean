module

public import RMNetwork.Main

@[expose] public section

open RMNetwork
namespace RMNetworkChallenge

/-- Theorem 1. Identification by the law of one block of the specified length. -/
theorem blockIdentifies {n r t q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (block : ∀ w : Word n q (blockLength n),
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') := by
  exact RMNetwork.blockIdentifies taxa alphabet N M hN hM μ p μ' p' params params' block

/-- Theorem 2. Pointwise consistency of the rational finite-grid estimator. -/
theorem gridConsistent {n r q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (hN : N.Valid) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (complete : Exhaustive candidates)
    (fallback : Candidate n) :
    Filter.Tendsto (successMass N μ p candidates fallback) Filter.atTop (nhds 1) := by
  exact RMNetwork.gridConsistent taxa alphabet N hN μ p params candidates complete fallback

/-- The valid candidate family is exhaustively enumerable. -/
theorem finiteCandidates (n : ℕ) (taxa : 2 ≤ n) :
    ∃ candidates : List (Candidate n), Exhaustive candidates := by
  exact RMNetwork.finiteCandidates n taxa

/-- Counting stage-grid-topology evaluations. Each model probability evaluation
has fixed arithmetic dimension at fixed n and q, as in Theorem 2. -/
theorem evaluationBound {n : ℕ} (candidates : List (Candidate n)) (s : ℕ) :
    (stageSchedule s candidates).length *
        (s+1)^2 ≤ s * (s+1)^2 * candidates.length := by
  exact RMNetwork.evaluationBound candidates s

end RMNetworkChallenge
