module
public import BetaFringes.Main
public noncomputable section
namespace BetaFringesChallenge
open BetaFringes Filter Topology
open scoped BigOperators

theorem splitFour (b : ℝ) (hb : -2 < b) : qBeta b 4 2 = p b := by
  apply BetaFringes.splitFour <;> assumption

theorem conditionalBinomial (q : Rule) (hq : proper q) (n m k : ℕ) (hn : 0<n) (hk : k ≤ m) :
    prob q n (fun t => mCount 4 t=m ∧ balancedFour t=k) =
    prob q n (fun t => mCount 4 t=m) * (m.choose k : ℝ)*(q 4 2)^k*(1-q 4 2)^(m-k) := by
  apply BetaFringes.conditionalBinomial <;> assumption

theorem abundance (q : Rule) (hq : proper q) (hm : moderate q) (k : ℕ) (hk : 2 ≤ k) :
    linearOften q k ∧ ∀ t, k * mCount k t ≤ leaves t := by
  apply BetaFringes.abundance <;> assumption

theorem allBeta (b : ℝ) (hb : -2 < b) :
    proper (qBeta b) ∧ moderate (qBeta b) := by
  apply BetaFringes.allBeta <;> assumption

theorem consistent (b : ℝ) (hb : -2 < b) (eps : ℝ) (he : 0 < eps) :
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t => eps < |estimate t-b|))
      Filter.atTop (nhds 0) := by
  apply BetaFringes.consistent <;> assumption

theorem gaussian (b : ℝ) (hb : -2 < b) (x : ℝ) :
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t =>
      Real.sqrt (mCount 4 t) * (estimate t-b) / sigma b ≤ x)) Filter.atTop (nhds (gaussCDF x)) := by
  apply BetaFringes.gaussian <;> assumption

theorem subFamilyBalance (lam eta : ℝ) (hl : 0≤lam) (he : 0≤eta) (hu : eta<1) :
    Balance (J lam eta) := by
  apply BetaFringes.subFamilyBalance <;> assumption

theorem finiteMean (q : Rule) (hq : proper q) (s : ℕ) (hs : 2≤s) (lam eta : ℝ) :
    ev q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i * conditionalMean q lam eta s i := by
  apply BetaFringes.finiteMean <;> assumption

theorem finiteVariance (q : Rule) (hq : proper q) (s : ℕ) (hs : 2≤s) (lam eta : ℝ) :
    variance q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i *
    (variance q i (J lam eta) + variance q (s-i) (J lam eta) +
    (conditionalMean q lam eta s i - ev q s (J lam eta))^2) := by
  apply BetaFringes.finiteVariance <;> assumption

theorem confidenceTransfer (b eps : ℝ) (hb : -2 < b) (hn : 0≤eps) (n : ℕ) (nPos : 0<n)
    (accept : ℕ → ℕ → ℝ → Prop) [∀ m j x, Decidable (accept m j x)]
    (h : ∀ m : ℕ, 1-eps ≤ ∑ j ∈ (Finset.range (m+1)).filter (fun j => accept m j (p b)),
      (m.choose j : ℝ)*(p b)^j*(1-p b)^(m-j)) :
    1-eps ≤ prob (qBeta b) n (fun t => accept (mCount 4 t) (balancedFour t) (p b)) := by
  apply BetaFringes.confidenceTransfer <;> assumption
end BetaFringesChallenge
