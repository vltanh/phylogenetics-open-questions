import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators
open MeasureTheory Finset

namespace MutationCollapseChallenge

-- BEGIN SHARED DEFINITIONS
/-- Conditional probability that a site matches, given a uniform latent variable.
For MSC--JC, b=1/4, c=3 exp(-lambda*tau)/4, and U=exp(-E), E~Exp(1). -/
noncomputable def matchChance (b c lam u : ℝ) : ℝ := b + c * u ^ lam

/-- The actual integrated all-match likelihood for a locus with k sites. -/
noncomputable def zeroProb (b c lam : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (matchChance b c lam u) ^ k

noncomputable def coefficient (b c : ℝ) (k j : ℕ) : ℝ :=
  c ^ j * b ^ (k - j) * (k.choose j : ℝ)

noncomputable def momentSum (b c lam : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), coefficient b c k j / (1 + lam * j)

/-- Valid matching channel, including the boundary b+c=1. -/
def Valid (b c lam : ℝ) : Prop :=
  0 ≤ b ∧ 0 < c ∧ b + c ≤ 1 ∧ 0 < lam

noncomputable def survive (b c lam : ℝ) (k : ℕ) : ℝ := 1 - zeroProb b c lam k

noncomputable def collapse {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  1 - ∏ i, (1 - q i)

noncomputable def exposure {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ := ∑ i, q i

/-- A concrete finite joint distribution of the locus zero indicators. -/
noncomputable def indicatorMass {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, if x i then q i else 1 - q i

noncomputable def designRisk {ι : Type*} [Fintype ι]
    (b c lam : ι → ℝ) (k : ι → ℕ) : ℝ :=
  collapse (fun i => zeroProb (b i) (c i) (lam i) (k i))

/-- Multiplicative improvement from adding one site after j extra sites.
The compulsory first site is already present. -/
noncomputable def gain (b c lam : ℝ) (j : ℕ) : ℝ :=
  survive b c lam (j + 2) / survive b c lam (j + 1)

def cells {ι : Type*} [Fintype ι] (a : ι → ℕ) : Finset (Sigma fun _ : ι => ℕ) :=
  Finset.univ.sigma (fun i => Finset.range (a i))

def SelectedDominates {ι : Type*} (R : ι → ℕ → ℝ) (a : ι → ℕ) : Prop :=
  ∀ i j, j < a i → ∀ l, R l (a l) ≤ R i j

noncomputable def bestIndex {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → ℕ → ℝ) (a : ι → ℕ) : ι :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => R i (a i))
    Finset.univ_nonempty)

noncomputable def greedy {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) : ℕ → (ι → ℕ)
  | 0 => fun _ => 0
  | n + 1 =>
      let a := greedy R n
      let i := bestIndex R a
      Function.update a i (a i + 1)
-- END SHARED DEFINITIONS

theorem exact_zero_law (b c lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    zeroProb b c lam k = momentSum b c lam k := by
  sorry

theorem zero_law_zero (b c lam : ℝ) : zeroProb b c lam 0 = 1 := by
  sorry

theorem zero_law_one (b c lam : ℝ) (hlam : 0 ≤ lam) :
    zeroProb b c lam 1 = b + c / (1 + lam) := by
  sorry

theorem zero_law_bounds {b c lam : ℝ} (h : Valid b c lam) (k : ℕ) :
    0 ≤ zeroProb b c lam k ∧ zeroProb b c lam k ≤ 1 := by
  sorry

theorem zero_law_antitone {b c lam : ℝ} (h : Valid b c lam) :
    Antitone (zeroProb b c lam) := by
  sorry

theorem zero_law_convex {b c lam : ℝ} (h : Valid b c lam) (k : ℕ) :
    zeroProb b c lam k - zeroProb b c lam (k+1) ≥
      zeroProb b c lam (k+1) - zeroProb b c lam (k+2) := by
  sorry

theorem survival_positive {b c lam : ℝ} (h : Valid b c lam) {k : ℕ} (hk : 1 ≤ k) :
    0 < survive b c lam k := by
  sorry

theorem survival_monotone {b c lam : ℝ} (h : Valid b c lam) :
    Monotone (survive b c lam) := by
  sorry

theorem gain_positive {b c lam : ℝ} (h : Valid b c lam) (j : ℕ) :
    0 < gain b c lam j := by
  sorry

theorem gain_antitone {b c lam : ℝ} (h : Valid b c lam) :
    Antitone (gain b c lam) := by
  sorry

theorem zero_law_recurrence (b c lam : ℝ) (hlam : 0 ≤ lam) (n : ℕ) :
    (1 + lam * (n+1)) * zeroProb b c lam (n+1) =
      (b+c)^(n+1) + lam * (n+1) * b * zeroProb b c lam n := by
  sorry

theorem zero_law_lower {b c lam : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hlam : 0 ≤ lam) (k : ℕ) :
    (b+c)^k / (1+lam*k) ≤ zeroProb b c lam k := by
  sorry

theorem unit_rate_closed_form (b c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    zeroProb b c 1 k = ((b+c)^(k+1) - b^(k+1)) / (c*(k+1)) := by
  sorry

theorem zero_law_upper {b c lam : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hlam : 0 < lam) (k : ℕ) :
    zeroProb b c lam k ≤
      ((b+c)^(k+1) - b^(k+1)) / (c*(k+1)*min 1 lam) := by
  sorry

theorem uniform_kernel_bounds {b c lam : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hlam : 0 < lam) (k : ℕ) :
    (b+c)^k / ((k+1)*max 1 lam) ≤ zeroProb b c lam k ∧
      zeroProb b c lam k ≤ (b+c)^(k+1) / (c*(k+1)*min 1 lam) := by
  sorry

theorem finite_risk_bounds {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    exposure q / (1+exposure q) ≤ collapse q ∧ collapse q ≤ exposure q := by
  sorry

theorem indicator_mass_nonnegative {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ι → Bool) :
    0 ≤ indicatorMass q x := by
  sorry

theorem indicator_mass_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    (∑ x : ι → Bool, indicatorMass q x) = 1 := by
  sorry

theorem literal_failure_probability {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    (∑ x ∈ Finset.univ.erase (fun _ : ι => false), indicatorMass q x) = collapse q := by
  sorry

theorem finite_survival_lower {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (r : ℝ) (hr : r < 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ r) :
    Real.exp (-exposure q / (1-r)) ≤ 1-collapse q := by
  sorry

theorem certificate_step {ι : Type*} [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hanti : ∀ i, Antitone (R i))
    (a : ι → ℕ) (ha : SelectedDominates R a) (i : ι)
    (hmax : ∀ l, R l (a l) ≤ R i (a i)) :
    SelectedDominates R (Function.update a i (a i+1)) := by
  sorry

theorem greedy_certificate {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hanti : ∀ i, Antitone (R i)) (n : ℕ) :
    SelectedDominates R (greedy R n) := by
  sorry

theorem greedy_budget {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (n : ℕ) : (∑ i, greedy R n i) = n := by
  sorry

theorem certificate_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hnonneg : ∀ i j, 0 ≤ R i j)
    (hanti : ∀ i, Antitone (R i)) (a v : ι → ℕ)
    (hc : (∑ i, a i) = ∑ i, v i) (ha : SelectedDominates R a) :
    (∏ x ∈ cells v, R x.1 x.2) ≤ ∏ x ∈ cells a, R x.1 x.2 := by
  sorry

theorem greedy_optimal {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hnonneg : ∀ i j, 0 ≤ R i j)
    (hanti : ∀ i, Antitone (R i)) (n : ℕ) (v : ι → ℕ)
    (hv : (∑ i, v i) = n) :
    (∏ x ∈ cells v, R x.1 x.2) ≤ ∏ x ∈ cells (greedy R n), R x.1 x.2 := by
  sorry

theorem optimal_site_allocation {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (b c lam : ι → ℝ) (h : ∀ i, Valid (b i) (c i) (lam i))
    (n : ℕ) (v : ι → ℕ) (hv : (∑ i, v i) = n) :
    designRisk b c lam
        (fun i => greedy (fun i => gain (b i) (c i) (lam i)) n i + 1) ≤
      designRisk b c lam (fun i => v i + 1) := by
  sorry

theorem balanced_allocation_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c lam : ℝ) (h : Valid b c lam) (a v : ι → ℕ)
    (hc : (∑ i, a i) = ∑ i, v i) (hbal : ∀ i l, a i ≤ a l+1) :
    designRisk (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun i => a i+1) ≤
      designRisk (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun i => v i+1) := by
  sorry

end MutationCollapseChallenge
