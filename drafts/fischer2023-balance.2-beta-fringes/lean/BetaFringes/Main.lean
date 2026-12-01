module
public import BetaFringes.Defs
public noncomputable section

namespace BetaFringes

theorem splitFour (b : ℝ) (hb : -2 < b) : qBeta b 4 2 = p b := by
  sorry

theorem conditionalBinomial (q : Rule) (hq : proper q) (n m k : ℕ) (hn : 0<n) (hk : k ≤ m) :
    prob q n (fun t => mCount 4 t=m ∧ balancedFour t=k) =
    prob q n (fun t => mCount 4 t=m) * (m.choose k : ℝ)*(q 4 2)^k*(1-q 4 2)^(m-k) := by
  sorry

theorem abundance (q : Rule) (hq : proper q) (hm : moderate q) (k : ℕ) (hk : 2 ≤ k) :
    linearOften q k ∧ ∀ t, k * mCount k t ≤ leaves t := by
  sorry

theorem allBeta (b : ℝ) (hb : -2 < b) :
    proper (qBeta b) ∧ moderate (qBeta b) := by
  sorry

theorem consistent (b : ℝ) (hb : -2 < b) (eps : ℝ) (he : 0 < eps) :
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t => eps < |estimate t-b|))
      Filter.atTop (nhds 0) := by
  sorry

theorem gaussian (b : ℝ) (hb : -2 < b) (x : ℝ) :
    Filter.Tendsto (fun n => prob (qBeta b) n (fun t =>
      Real.sqrt (mCount 4 t) * (estimate t-b) / sigma b ≤ x)) Filter.atTop (nhds (gaussCDF x)) := by
  sorry

theorem subFamilyBalance (lam eta : ℝ) (hl : 0≤lam) (he : 0≤eta) (hu : eta<1) :
    Balance (J lam eta) := by
  sorry

theorem finiteMean (q : Rule) (hq : proper q) (s : ℕ) (hs : 2≤s) (lam eta : ℝ) :
    ev q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i * conditionalMean q lam eta s i := by
  sorry

theorem finiteVariance (q : Rule) (hq : proper q) (s : ℕ) (hs : 2≤s) (lam eta : ℝ) :
    variance q s (J lam eta) = ∑ i ∈ Finset.Icc 1 (s-1), q s i *
    (variance q i (J lam eta) + variance q (s-i) (J lam eta) +
    (conditionalMean q lam eta s i - ev q s (J lam eta))^2) := by
  sorry

theorem confidenceTransfer (b eps : ℝ) (hb : -2 < b) (hn : 0≤eps) (n : ℕ) (nPos : 0<n)
    (accept : ℕ → ℕ → ℝ → Prop) [∀ m j x, Decidable (accept m j x)]
    (h : ∀ m : ℕ, 1-eps ≤ ∑ j ∈ (Finset.range (m+1)).filter (fun j => accept m j (p b)),
      (m.choose j : ℝ)*(p b)^j*(1-p b)^(m-j)) :
    1-eps ≤ prob (qBeta b) n (fun t => accept (mCount 4 t) (balancedFour t) (p b)) := by
  sorry

end BetaFringes
