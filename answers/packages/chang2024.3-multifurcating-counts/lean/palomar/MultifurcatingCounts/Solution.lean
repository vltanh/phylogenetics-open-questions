module
public import MultifurcatingCounts.Results
public noncomputable section

namespace MultifurcatingCountsChallenge
open MultifurcatingCounts Filter

theorem coefficient_equation {k : ℕ} {U : Set ℕ} (hU : admissible U) (v : Index k) :
    localCoeff U v = rootStep U (localCoeff U) v := by
  exact MultifurcatingCounts.coefficient_equation hU v

theorem exact_formula (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hn : 0 < n) (hd : profileOK d) (hU : admissible U) :
    (networkCount n d U mixed : ℚ) = formula n d U mixed := by
  exact MultifurcatingCounts.exact_formula n d U mixed hn hd hU

theorem home_bound (n : ℕ) (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hn : 0 < n) (hd : profileOK d) (hU : admissible U) (hk : n ≤ d.length) :
    networkCount n d U mixed = 0 := by
  exact MultifurcatingCounts.home_bound n d U mixed hn hd hU hk

theorem fixed_profile (d : List ℕ) (U : Set ℕ) (mixed : Bool) (tau : ℝ)
    (hd : profileOK d) (hU : admissible U) (ht : 0 < tau) (hp : phiPrime U tau = 1) :
    Tendsto (fun n => (networkCount n d U mixed : ℝ) / mainTerm n d U mixed tau)
      atTop (nhds 1) := by
  exact MultifurcatingCounts.fixed_profile d U mixed tau hd hU ht hp

theorem root_concentration (d : List ℕ) (U : Set ℕ) (mixed : Bool)
    (hne : d ≠ []) (hd : profileOK d) (hU : admissible U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 - (rootCount n d U mixed : ℝ) / (networkCount n d U mixed : ℝ) ≤ c / Real.sqrt n := by
  exact MultifurcatingCounts.root_concentration d U mixed hne hd hU

theorem rank_total (r : ℕ) (U : Set ℕ) (mixed : Bool) (tau : ℝ)
    (hU : admissible U) (ht : 0 < tau) (hp : phiPrime U tau = 1) :
    Tendsto (fun n => (rankCount n r U mixed : ℝ) / mainTerm n (List.replicate r 2) U mixed tau)
      atTop (nhds 1) := by
  exact MultifurcatingCounts.rank_total r U mixed tau hU ht hp

theorem binary_concentration (r : ℕ) (U : Set ℕ) (mixed : Bool) (hU : admissible U) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 - (networkCount n (List.replicate r 2) U mixed : ℝ) / (rankCount n r U mixed : ℝ) ≤ c/n := by
  exact MultifurcatingCounts.binary_concentration r U mixed hU

end MultifurcatingCountsChallenge
