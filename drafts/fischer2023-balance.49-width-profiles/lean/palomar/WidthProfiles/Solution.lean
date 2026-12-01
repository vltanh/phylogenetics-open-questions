module
public import WidthProfiles.Results
public noncomputable section

namespace WidthProfilesChallenge
open WidthProfiles

theorem next_level (h : ℕ) (t : Tree) : level false (h+1) t = 2*level true h t :=
  WidthProfiles.next_level h t

theorem all_width (t : Tree) (ht : 2 ≤ t.leaves) : width false t = 2*width true t :=
  WidthProfiles.all_width t ht

theorem normalization (m : Model) (n : ℕ) (hn : 1 ≤ n) :
    (∑ t ∈ shapes n, weight m t) = total m n :=
  WidthProfiles.normalization m n hn

theorem frontier_correct (m : Model) (n cap : ℕ) (hn : 1 ≤ n) :
    cdfMass m n cap = frontier m n cap :=
  WidthProfiles.frontier_correct m n cap hn

theorem slots_correct (n cap : ℕ) (hn : 1 ≤ n) :
    cdfMass .uniform n cap = slots cap n 1 (n-1) :=
  WidthProfiles.slots_correct n cap hn

theorem exact_moments (m : Model) (n d : ℕ) (hn : 2 ≤ n) :
    moment m n d = exactMoment m n d :=
  WidthProfiles.exact_moments m n d hn

theorem exact_variance (m : Model) (n : ℕ) (hn : 2 ≤ n) :
    variance m n = exactMoment m n 2 - (exactMoment m n 1)^2 :=
  WidthProfiles.exact_variance m n hn

theorem singleton (m : Model) : moment m 1 1 = 1 ∧ variance m 1 = 0 :=
  WidthProfiles.singleton m

theorem four_leaves :
    moment .uniform 4 1 = 12/5 ∧ variance .uniform 4 = 16/25 ∧
    moment .yule 4 1 = 8/3 ∧ variance .yule 4 = 8/9 :=
  WidthProfiles.four_leaves

theorem uniform_limits :
    Filter.Tendsto (fun m : ℕ => (moment .uniform (m+1) 1 : ℝ) / Real.sqrt m)
      Filter.atTop (nhds (Real.sqrt Real.pi)) ∧
    Filter.Tendsto (fun m : ℕ => (variance .uniform (m+1) : ℝ) / m)
      Filter.atTop (nhds (Real.pi^2 / 3 - Real.pi)) :=
  WidthProfiles.uniform_limits

theorem skeleton_limit (t : ℕ → Tree) (ht : ∀ m, (t m).leaves = m+1)
    (h : Filter.Tendsto (fun m : ℕ => (width true (t m) : ℝ) *
      Real.sqrt (4 * Real.pi * Real.log m) / m) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m : ℕ => (width false (t m) : ℝ) *
      Real.sqrt (Real.pi * Real.log m) / m) Filter.atTop (nhds 1) :=
  WidthProfiles.skeleton_limit t ht h

end WidthProfilesChallenge
