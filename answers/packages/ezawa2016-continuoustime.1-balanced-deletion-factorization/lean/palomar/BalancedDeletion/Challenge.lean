module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace BalancedDeletion

abbrev State (n : ℕ) := Finset (Fin n)
abbrev Rates (n : ℕ) := State n → Fin n → ℝ

def unitRates (n : ℕ) : Rates n := fun _ _ => 1

noncomputable def outgoing {n : ℕ} (w : Rates n) (S : State n) : ℝ :=
  ∑ i ∈ S, w S i

noncomputable def incoming {n : ℕ} (w : Rates n) (S : State n) : ℝ :=
  ∑ i ∈ Sᶜ, w (insert i S) i

def Nonnegative {n : ℕ} (w : Rates n) : Prop :=
  ∀ S i, i ∈ S → 0 ≤ w S i

def Balanced {n : ℕ} (w : Rates n) : Prop :=
  ∀ S, outgoing w S = (S.card : ℝ) ∧
    incoming w S = ((n - S.card : ℕ) : ℝ)

noncomputable def forward {n : ℕ} (w : Rates n)
    (p : State n → ℝ) (S : State n) : ℝ :=
  (∑ i ∈ Sᶜ, w (insert i S) i * p (insert i S)) - outgoing w S * p S

def IsForwardSolution {n : ℕ} (w : Rates n)
    (p : ℝ → State n → ℝ) : Prop :=
  (∀ S, p 0 S = if S = Finset.univ then 1 else 0) ∧
  (∀ S t, HasDerivAt (fun u => p u S) (forward w (p t) S) t)

noncomputable def profile (n : ℕ) (c : ℝ) (S : State n) : ℝ :=
  c ^ (n - S.card)

noncomputable def noEvent (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * t)

noncomputable def localFactor (t : ℝ) : ℝ := Real.exp t - 1

noncomputable def iidLaw (n : ℕ) (t : ℝ) (S : State n) : ℝ :=
  noEvent n t * profile n (localFactor t) S

def Local {n : ℕ} (w : Rates n) : Prop :=
  ∀ S T i, i ∈ S → i ∈ T → w S i = w T i

/-- One oriented circulation on the six edges from pairs to singletons. -/
noncomputable def cycleRates (e : ℝ) : Rates 3 := fun S i =>
  if (S = {0, 1} ∧ i = 0) ∨ (S = {1, 2} ∧ i = 1) ∨
      (S = {0, 2} ∧ i = 2) then 1 + e
  else if (S = {0, 1} ∧ i = 1) ∨ (S = {1, 2} ∧ i = 2) ∨
      (S = {0, 2} ∧ i = 0) then 1 - e
  else 1

/-- The two-site process obtained by starting the three-site example after site 2
has already been deleted. It is used to expose the fixed-ancestor boundary. -/
noncomputable def pairRates (e : ℝ) : Rates 2 := fun S i =>
  if S = Finset.univ then (if i = 0 then 1 + e else 1 - e) else 1

noncomputable def pairLaw (e t : ℝ) (S : State 2) : ℝ :=
  if S = {0} then (1 - e) * iidLaw 2 t S
  else if S = {1} then (1 + e) * iidLaw 2 t S
  else iidLaw 2 t S

/-- Exact sum of products of rates over all r-deletion histories ending at S.
The recurrence chooses the last deleted site, so distinct temporal orders remain
distinct histories. Waiting-time factors are excluded from this finite sum. -/
noncomputable def historyMass {n : ℕ} (w : Rates n) : ℕ → State n → ℝ
  | 0, S => if S = Finset.univ then 1 else 0
  | r + 1, S => ∑ i ∈ Sᶜ, w (insert i S) i * historyMass w r (insert i S)

end BalancedDeletion
-- END SHARED DEFINITIONS

namespace BalancedDeletionChallenge

open BalancedDeletion

variable {n : ℕ}

theorem balanced_iff_two_probes (w : Rates n) :
    Balanced w ↔ ∀ S,
      forward w (profile n 1) S = forward (unitRates n) (profile n 1) S ∧
      forward w (profile n 2) S = forward (unitRates n) (profile n 2) S := by
  sorry

theorem forward_unique (w : Rates n) (p q : ℝ → State n → ℝ)
    (hp : IsForwardSolution w p) (hq : IsForwardSolution w q) : p = q := by
  sorry

theorem iid_forward_iff_balanced (w : Rates n) :
    IsForwardSolution w (iidLaw n) ↔ Balanced w := by
  sorry

theorem endpoint_law_iff_balanced (w : Rates n) (p : ℝ → State n → ℝ)
    (hp : IsForwardSolution w p) : p = iidLaw n ↔ Balanced w := by
  sorry

theorem iid_nonnegative (t : ℝ) (ht : 0 ≤ t) (S : State n) :
    0 ≤ iidLaw n t S := by
  sorry

theorem iid_normalized (t : ℝ) : (∑ S : State n, iidLaw n t S) = 1 := by
  sorry

theorem one_deletion_ratio (t : ℝ) (i : Fin n) :
    iidLaw n t (Finset.univ.erase i) / noEvent n t = localFactor t := by
  sorry

theorem factorization_from_isolated_histories (t : ℝ) (S : State n) :
    iidLaw n t S = noEvent n t *
      ∏ i ∈ Sᶜ, (iidLaw n t (Finset.univ.erase i) / noEvent n t) := by
  sorry

theorem exit_increment (w : Rates n) (h : Balanced w) (S : State n)
    (i : Fin n) (hi : i ∈ S) : outgoing w (S.erase i) - outgoing w S = -1 := by
  sorry

theorem history_mass_formula (w : Rates n)
    (hin : ∀ S, incoming w S = ((n - S.card : ℕ) : ℝ)) :
    ∀ r S, historyMass w r S =
      if r = n - S.card then (Nat.factorial r : ℝ) else 0 := by
  sorry

theorem cycle_balanced (e : ℝ) : Balanced (cycleRates e) := by
  sorry

theorem cycle_strictly_positive (e : ℝ) (hl : -1 < e) (hu : e < 1) :
    ∀ S i, i ∈ S → 0 < cycleRates e S i := by
  sorry

theorem cycle_not_local (e : ℝ) (he : e ≠ 0) : ¬ Local (cycleRates e) := by
  sorry

theorem cycle_two_deletion_weights (e : ℝ) :
    cycleRates e Finset.univ 0 * cycleRates e {1, 2} 1 +
    cycleRates e Finset.univ 1 * cycleRates e {0, 2} 0 = 2 := by
  sorry

theorem three_site_classification (w : Rates 3) (hb : Balanced w) :
    ∀ S i, i ∈ S → w S i = cycleRates (w {0, 1} 0 - 1) S i := by
  sorry

theorem three_site_nonnegative_classification (w : Rates 3)
    (hb : Balanced w) (hw : Nonnegative w) :
    ∃ e : ℝ, -1 ≤ e ∧ e ≤ 1 ∧
      ∀ S i, i ∈ S → w S i = cycleRates e S i := by
  sorry

theorem minimal_three_sites (n : ℕ) (hn : n ≤ 2) (w : Rates n)
    (hb : Balanced w) : Local w := by
  sorry

theorem cycle_pair_restriction (e : ℝ) :
    cycleRates e {0, 1} 0 = pairRates e Finset.univ 0 ∧
    cycleRates e {0, 1} 1 = pairRates e Finset.univ 1 ∧
    cycleRates e {0} 0 = pairRates e {0} 0 ∧
    cycleRates e {1} 1 = pairRates e {1} 1 := by
  sorry

theorem pair_forward (e : ℝ) : IsForwardSolution (pairRates e) (pairLaw e) := by
  sorry

theorem pair_factorization_gap (e t : ℝ) :
    pairLaw e t ∅ - pairLaw e t {0} * pairLaw e t {1} /
      pairLaw e t Finset.univ =
    noEvent 2 t * e ^ 2 * (localFactor t) ^ 2 := by
  sorry

theorem pair_factorization_fails (e t : ℝ) (he : e ≠ 0) (ht : 0 < t) :
    pairLaw e t ∅ ≠ pairLaw e t {0} * pairLaw e t {1} /
      pairLaw e t Finset.univ := by
  sorry

theorem factorable_nonlocal_family (e : ℝ) (hl : -1 < e) (hu : e < 1)
    (he : e ≠ 0) :
    Nonnegative (cycleRates e) ∧
    IsForwardSolution (cycleRates e) (iidLaw 3) ∧
    ¬ Local (cycleRates e) ∧
    (∀ S i, i ∈ S → outgoing (cycleRates e) (S.erase i) -
      outgoing (cycleRates e) S = -1) ∧
    (∀ t S, iidLaw 3 t S = noEvent 3 t *
      ∏ i ∈ Sᶜ, (iidLaw 3 t (Finset.univ.erase i) / noEvent 3 t)) := by
  sorry

end BalancedDeletionChallenge
