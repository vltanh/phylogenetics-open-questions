import IslandPeaks.Defs

set_option autoImplicit false

open scoped BigOperators

namespace IslandPeaksChallenge

open IslandPeaks

noncomputable section

/-- Theorem 1, sharp component and peak bounds. -/
theorem peakBounds {V : Type*} [Fintype V] (G : SimpleGraph V) (s : V)
    (water : ℝ) (lo hi f : V → ℝ) (hs : water ≤ lo s)
    (h : admitted lo hi f) :
    island G water lo s ⊆ island G water f s ∧
    island G water f s ⊆ island G water hi s ∧
    peak G water lo s ≤ peak G water f s ∧ peak G water f s ≤ peak G water hi s := by
  sorry

/-- Theorem 1, the same interval completion attains the ratio bound. -/
theorem peakRatio {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s p : V) (water : ℝ) (lo hi : V → ℝ)
    (hw : 0 < water) (hlo : ∀ x, 0 ≤ lo x ∧ lo x ≤ hi x)
    (hp : p ∈ island G water lo s) :
    (∀ f : V → ℝ, admitted lo hi f →
      peak G water f s / f p ≤ ratioBound G water lo hi s p) ∧
    (let f := fun x => if x = p then lo p else hi x
     admitted lo hi f ∧ peak G water f s / f p = ratioBound G water lo hi s p) := by
  sorry

/-- Theorem 2, the envelope and smallest scalar domination of a common pilot. -/
theorem edgeEnvelope {S : Type*} [Fintype S] [DecidableEq S]
    (pi : S → ℝ) (a b m : ℝ)
    (hpi : ∀ i, 0 < pi i) (hsum : ∑ i, pi i = 1)
    (hm : (∀ i, m ≤ pi i) ∧ ∃ i, pi i = m)
    (hab : 0 ≤ a ∧ a ≤ b ∧ b ≤ 1) :
    a ≤ pilot m a b ∧ pilot m a b ≤ b ∧
    (∀ x ∈ Set.Icc a b, ∀ i j, transition pi x i j ≤ envelope pi a b i j) ∧
    (∀ i j, envelope pi a b i j ≤ rho m a b * transition pi (pilot m a b) i j) ∧
    (∀ z ∈ Set.Icc a b, ∀ c : ℝ,
      (∀ i j, envelope pi a b i j ≤ c * transition pi z i j) → rho m a b ≤ c) := by
  sorry

/-- Theorem 2, substitute nonnegative envelopes into the likelihood recurrence. -/
theorem boxLikelihood {V E S I : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype S] [DecidableEq S] [Fintype I]
    (pi : S → ℝ) (root : V) (src dst : E → V) (obs : I → V → Option S)
    (weights : I → ℕ) (a b x : E → ℝ) (m : ℝ)
    (hpi : ∀ i, 0 < pi i) (hsum : ∑ i, pi i = 1)
    (hm : (∀ i, m ≤ pi i) ∧ ∃ i, pi i = m)
    (hab : ∀ e, 0 ≤ a e ∧ a e ≤ b e ∧ b e ≤ 1)
    (hx : inBox a b x) :
    let L := alignmentLikelihood pi root src dst obs weights
    let U := L (fun e => envelope pi (a e) (b e))
    let low := L (fun e => transition pi (pilot m (a e) (b e)))
    L (fun e => transition pi (x e)) ≤ U ∧
      U ≤ low * (∏ e, rho m (a e) (b e)) ^ (∑ i, weights i) := by
  sorry

/-- Theorem 3, exact single-site branch-profile maximum occurs at a reset corner. -/
theorem singleSiteCorner {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype S] [DecidableEq S]
    (pi : S → ℝ) (root : V) (src dst : E → V) (obs : V → Option S)
    (hpi : ∀ i, 0 < pi i) (hsum : ∑ i, pi i = 1) :
    let L := fun x => siteLikelihood pi root src dst obs (fun e => transition pi (x e))
    ∃ bits : E → Bool, ∀ x, inBox (fun _ => 0) (fun _ => 1) x →
      L x ≤ L (corner bits) := by
  sorry

/-- Theorem 3, the dynamic program computes the exact closed weight at each status. -/
theorem openComponentDP {S : Type*} [Fintype S] [DecidableEq S]
    (pi : S → ℝ) (hpi : ∀ i, 0 < pi i) (T : ObsTree S) (state : Option S) :
    openDP pi T state = bestStatus (deletionChoices pi T) state := by
  sorry

end

end IslandPeaksChallenge
