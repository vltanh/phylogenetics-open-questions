import NJRadius.Main

namespace NJRadiusChallenge

open NJRadius

theorem separation {n : ℕ} (a : Vec n) (e : Data n) (g r : ℝ)
    (hg : 0 ≤ g) (ha : 0 < (qdot a a : ℝ))
    (hgap : dot a e ≤ -g) (hr : r * (qdot a a : ℝ) ≤ g ^ 2) :
    r ≤ normSq e := by
  exact NJRadius.separation a e g r hg ha hgap hr

theorem certificate_lower_bound {n : ℕ} (splits : List ℕ) (r : ℚ)
    (h : Trace) (w : Weights) (l p : ℕ → ℝ) (e : Data n)
    (hc : Certificate n splits r h w)
    (hl : ∀ t ∈ Finset.range splits.length, 1 ≤ l t)
    (hrun : admissible n h (fun i => model n splits l p i + e i)) :
    (r : ℝ) ≤ normSq e := by
  exact NJRadius.certificate_lower_bound splits r h w l p e hc hl hrun

theorem five_coverage :
    ∀ i : Fin (allTraces 5 2).length,
      correct 5 fiveSplits ((allTraces 5 2)[i]) ∨
      Certificate 5 fiveSplits (4/3) ((allTraces 5 2)[i]) (fiveWitness i) := by
  exact NJRadius.five_coverage

theorem caterpillar_coverage :
    ∀ i : Fin (allTraces 6 3).length,
      correct 6 caterpillarSplits ((allTraces 6 3)[i]) ∨
      Certificate 6 caterpillarSplits (16/11) ((allTraces 6 3)[i])
        (caterpillarWitness i) := by
  exact NJRadius.caterpillar_coverage

theorem balanced_coverage :
    ∀ i : Fin (allTraces 6 3).length,
      correct 6 balancedSplits ((allTraces 6 3)[i]) ∨
      Certificate 6 balancedSplits (16/9) ((allTraces 6 3)[i])
        (balancedWitness i) := by
  exact NJRadius.balanced_coverage

theorem first_five_lower (l p : ℕ → ℝ) (e : Data 5)
    (i : Fin (allTraces 5 1).length)
    (hl : ∀ t ∈ Finset.range fiveSplits.length, 1 ≤ l t)
    (hbad : ¬ correct 5 fiveSplits ((allTraces 5 1)[i]))
    (hrun : admissible 5 ((allTraces 5 1)[i])
      (fun k => model 5 fiveSplits l p k + e k)) :
    (8/3 : ℝ) ≤ normSq e := by
  exact NJRadius.first_five_lower l p e i hl hbad hrun

theorem first_caterpillar_lower (l p : ℕ → ℝ) (e : Data 6)
    (i : Fin (allTraces 6 1).length)
    (hl : ∀ t ∈ Finset.range caterpillarSplits.length, 1 ≤ l t)
    (hbad : ¬ correct 6 caterpillarSplits ((allTraces 6 1)[i]))
    (hrun : admissible 6 ((allTraces 6 1)[i])
      (fun k => model 6 caterpillarSplits l p k + e k)) :
    (12/5 : ℝ) ≤ normSq e := by
  exact NJRadius.first_caterpillar_lower l p e i hl hbad hrun

theorem first_balanced_lower (l p : ℕ → ℝ) (e : Data 6)
    (i : Fin (allTraces 6 1).length)
    (hl : ∀ t ∈ Finset.range balancedSplits.length, 1 ≤ l t)
    (hbad : ¬ correct 6 balancedSplits ((allTraces 6 1)[i]))
    (hrun : admissible 6 ((allTraces 6 1)[i])
      (fun k => model 6 balancedSplits l p k + e k)) :
    (48/11 : ℝ) ≤ normSq e := by
  exact NJRadius.first_balanced_lower l p e i hl hbad hrun

theorem five_witness :
    RationalWitness 5 fiveSplits (4/3) fiveTrace fiveError := by
  exact NJRadius.five_witness

theorem caterpillar_witness :
    RationalWitness 6 caterpillarSplits (16/11) caterpillarTrace caterpillarError := by
  exact NJRadius.caterpillar_witness

theorem balanced_witness :
    RationalWitness 6 balancedSplits (16/9) balancedTrace balancedError := by
  exact NJRadius.balanced_witness

theorem five_radius :
    IsGreatest {r : ℝ | SafeSquared 5 fiveSplits r} (4/3 : ℝ) := by
  exact NJRadius.five_radius

theorem caterpillar_radius :
    IsGreatest {r : ℝ | SafeSquared 6 caterpillarSplits r} (16/11 : ℝ) := by
  exact NJRadius.caterpillar_radius

theorem balanced_radius :
    IsGreatest {r : ℝ | SafeSquared 6 balancedSplits r} (16/9 : ℝ) := by
  exact NJRadius.balanced_radius

end NJRadiusChallenge
