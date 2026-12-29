module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ExactTopology

open scoped BigOperators

abbrev Counts := ℕ × ℕ × ℕ

def step0 (x : Counts) : Counts := (x.1 + 1, x.2.1, x.2.2)
def step1 (x : Counts) : Counts := (x.1, x.2.1 + 1, x.2.2)
def step2 (x : Counts) : Counts := (x.1, x.2.1, x.2.2 + 1)

/-- Replacing a rival observation by the nominated topology cannot increase the test. -/
def Down (f : Counts → ℝ) : Prop :=
  ∀ x, f (step0 x) ≤ f (step1 x) ∧ f (step0 x) ≤ f (step2 x)

/-- Independent observations; the two rival probabilities may vary with the locus. -/
def Admissible (b c : ℕ → ℝ) : Prop :=
  ∀ k, 0 ≤ b k ∧ b k ≤ (1 / 3 : ℝ) ∧ 0 ≤ c k ∧ c k ≤ (1 / 3 : ℝ)

noncomputable def expectation (b c : ℕ → ℝ) : ℕ → (Counts → ℝ) → Counts → ℝ
  | 0, f, x => f x
  | n + 1, f, x =>
      (1 - b n - c n) * expectation b c n f (step0 x) +
      b n * expectation b c n f (step1 x) +
      c n * expectation b c n f (step2 x)

noncomputable def star (n : ℕ) (f : Counts → ℝ) (x : Counts) : ℝ :=
  expectation (fun _ => 1 / 3) (fun _ => 1 / 3) n f x

/-- The actual ordered-sample likelihood on one closed MSC ray.
Saturating the count only extends this profile harmlessly beyond sample size n. -/
noncomputable def likelihood (n k : ℕ) (p : ℝ) : ℝ :=
  p ^ min k n * ((1 - p) / 2) ^ (n - min k n)

noncomputable def profile (n k : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ p : ℝ, (1 / 3 : ℝ) ≤ p ∧ p ≤ 1 ∧ y = likelihood n k p}

/-- Ratio of the best of the three ray likelihoods to the nominated ray likelihood. -/
noncomputable def softScore (F : ℕ → ℝ) (x : Counts) : ℝ :=
  max 1 (max (F x.2.1) (F x.2.2) / F x.1)

noncomputable def softLRT (n : ℕ) : Counts → ℝ := softScore (profile n)

noncomputable def hardLRT (n : ℕ) (x : Counts) : ℝ :=
  max (profile n x.1) (max (profile n x.2.1) (profile n x.2.2)) /
    ((1 / 3 : ℝ) ^ n)

noncomputable def rejectGE (t : ℝ) (score : Counts → ℝ) (x : Counts) : ℝ :=
  if t ≤ score x then 1 else 0

noncomputable def softSize (n : ℕ) (b c : ℕ → ℝ) (t : ℝ) : ℝ :=
  expectation b c n (rejectGE t (softLRT n)) (0, 0, 0)

/-- Inclusive upper-tail mass on a finite weighted sample space. -/
noncomputable def tailMass {Ω : Type*} [DecidableEq Ω] (s : Finset Ω)
    (w score : Ω → ℝ) (t : ℝ) : ℝ :=
  ∑ x ∈ s.filter (fun x => t ≤ score x), w x

end ExactTopology
-- END SHARED DEFINITIONS

namespace ExactTopologyChallenge

open ExactTopology
open scoped BigOperators

theorem expectation_bounds (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    (f : Counts → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : Counts) :
    0 ≤ expectation b c n f x ∧ expectation b c n f x ≤ 1 := by
  sorry

theorem star_least_favorable (b c : ℕ → ℝ) (h : Admissible b c) (n : ℕ)
    {f : Counts → ℝ} (hf : Down f) (x : Counts) :
    expectation b c n f x ≤ star n f x := by
  sorry

theorem profile_pos (n k : ℕ) : 0 < profile n k := by
  sorry

theorem profile_monotone (n : ℕ) : Monotone (profile n) := by
  sorry

theorem softLRT_down (n : ℕ) : Down (softLRT n) := by
  sorry

theorem soft_tail_bound (n : ℕ) (b c : ℕ → ℝ) (h : Admissible b c) (t : ℝ) :
    softSize n b c t ≤ softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t := by
  sorry

theorem calibrated_soft_test (n : ℕ) (b c : ℕ → ℝ) (h : Admissible b c)
    (t α : ℝ) (hcal : softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t ≤ α) :
    softSize n b c t ≤ α := by
  sorry

theorem soft_msc_uniform (n : ℕ) {p : ℝ} (hp : (1 / 3 : ℝ) ≤ p) (hp' : p ≤ 1)
    (t : ℝ) :
    softSize n (fun _ => (1 - p) / 2) (fun _ => (1 - p) / 2) t ≤
      softSize n (fun _ => 1 / 3) (fun _ => 1 / 3) t := by
  sorry

theorem hardLRT_max_count (n : ℕ) (x : Counts) :
    hardLRT n x = profile n (max x.1 (max x.2.1 x.2.2)) / ((1 / 3 : ℝ) ^ n) := by
  sorry

theorem discrete_tail_valid {Ω : Type*} [DecidableEq Ω] (s : Finset Ω)
    (w score : Ω → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (α : ℝ) (hα : 0 ≤ α) :
    (∑ x ∈ s.filter (fun x => tailMass s w score (score x) ≤ α), w x) ≤ α := by
  sorry

end ExactTopologyChallenge
