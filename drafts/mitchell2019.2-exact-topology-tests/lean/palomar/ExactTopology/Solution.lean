module

public import ExactTopology.Main

@[expose] public section

namespace ExactTopologyChallenge

open ExactTopology
open scoped BigOperators

theorem expectation_bounds (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    (f : Counts → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Counts) :
    0 ≤ expectation b c n f x ∧ expectation b c n f x ≤ 1 := by
  exact ExactTopology.expectation_bounds b c h n f hf x

theorem star_least_favorable (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    {f : Counts → ℝ} (hf : Down f) (x : Counts) :
    expectation b c n f x ≤ star n f x := by
  exact ExactTopology.star_least_favorable b c h n hf x

theorem profile_pos (n k : ℕ) : 0 < profile n k := by
  exact ExactTopology.profile_pos n k

theorem profile_monotone (n : ℕ) : Monotone (profile n) := by
  exact ExactTopology.profile_monotone n

theorem softLRT_down (n : ℕ) : Down (softLRT n) := by
  exact ExactTopology.softLRT_down n

theorem soft_tail_bound (n : ℕ) (b c : ℕ → ℝ) (h : Admissible b c) (t : ℝ) :
    softSize n b c t ≤ softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t := by
  exact ExactTopology.soft_tail_bound n b c h t

theorem calibrated_soft_test (n : ℕ) (b c : ℕ → ℝ) (h : Admissible b c)
    (t α : ℝ) (hcal : softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t ≤ α) :
    softSize n b c t ≤ α := by
  exact ExactTopology.calibrated_soft_test n b c h t α hcal

theorem soft_msc_uniform (n : ℕ) {p : ℝ} (hp : (1 / 3 : ℝ) ≤ p) (hp' : p ≤ 1)
    (t : ℝ) :
    softSize n (fun _ => (1 - p) / 2) (fun _ => (1 - p) / 2) t ≤
      softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t := by
  exact ExactTopology.soft_msc_uniform n hp hp' t

theorem hardLRT_max_count (n : ℕ) (x : Counts) :
    hardLRT n x = profile n (max x.1 (max x.2.1 x.2.2)) / ((1 / 3 : ℝ) ^ n) := by
  exact ExactTopology.hardLRT_max_count n x

theorem discrete_tail_valid {Ω : Type*} [DecidableEq Ω] (s : Finset Ω)
    (w score : Ω → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (α : ℝ) (hα : 0 ≤ α) :
    (∑ x ∈ s.filter (fun x => tailMass s w score (score x) ≤ α), w x) ≤ α := by
  exact ExactTopology.discrete_tail_valid s w score hw α hα

end ExactTopologyChallenge
