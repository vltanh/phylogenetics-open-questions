module

public import Mathlib

@[expose] public section

/-! Fixed-ancestor single-site deletion models. Inactive rate entries are ignored.
The forward equation is the literal finite-state generator, not an assumed
factorization. A state records the surviving mutable sites; immutable separating
anchors are suppressed from this encoding. -/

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
