module

public import Mathlib

@[expose] public section

/-! Deletion rates and finite forward equations. In the single-site model, a state
records the surviving mutable sites. In the two-region model, a state records
the deletion choice in each region. Anchors persist in either model. -/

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

/-- A region is active until one of its alternative deletions occurs. -/
abbrev Region := Option Bool
abbrev Layout := Region × Region

def cutSize : Region → ℕ
  | none => 0
  | some false => 1
  | some true => 2

def layoutLength (x : Layout) : ℕ :=
  1 + (2 - cutSize x.1) + 1 + (6 - 3*cutSize x.2) + 1

/-- Use parameter e on the left and -e on the right. -/
noncomputable def cutRate (e : ℝ) (remote : Region) (b : Bool) : ℝ :=
  match remote with
  | none => 1/2
  | some a => if a = b then (1+e)/2 else (1-e)/2

noncomputable def regionLaw (e t : ℝ) (remote : Region) : Region → Region → ℝ
  | none, none => Real.exp (-t)
  | none, some b => cutRate e remote b * (1 - Real.exp (-t))
  | some a, y => if y = some a then 1 else 0

noncomputable def layoutLaw (e t : ℝ) (x y : Layout) : ℝ :=
  regionLaw e t x.2 x.1 y.1 * regionLaw (-e) t x.1 x.2 y.2

noncomputable def slotFlow (e : ℝ) (remote : Region) (p : Region → ℝ) : Region → ℝ
  | none => -p none
  | some b => cutRate e remote b * p none

/-- Forward operator with rates taken at the actual predecessor state. -/
noncomputable def layoutFlow (e : ℝ) (p : Layout → ℝ) (y : Layout) : ℝ :=
  slotFlow e y.2 (fun a => p (a,y.2)) y.1 + slotFlow (-e) y.1 (fun b => p (y.1,b)) y.2

def LayoutSolution (e : ℝ) (x : Layout) (p : ℝ → Layout → ℝ) : Prop :=
  (∀ y, p 0 y = if y = x then 1 else 0) ∧
    ∀ y t, HasDerivAt (fun u => p u y) (layoutFlow e (p t) y) t

noncomputable def layoutExit (e : ℝ) (x : Layout) : ℝ :=
  (if x.1 = none then ∑ b, cutRate e x.2 b else 0) +
    (if x.2 = none then ∑ b, cutRate (-e) x.1 b else 0)

def RateLocal (e : ℝ) : Prop :=
  ∀ (r s : Region) (b : Bool), cutRate e r b = cutRate e s b

/-- A positive run is possible only in an active region.
The right-hand unit of length is three and the left-hand unit is one. -/
def destination (scale : ℕ) (x : Region) (a : ℕ) : Option Region :=
  if a = 0 then some x
  else if x = none ∧ a = scale then some (some false)
  else if x = none ∧ a = 2*scale then some (some true)
  else none

noncomputable def alignmentLaw (x : Layout) (p : Layout → ℝ) (a b : ℕ) : ℝ :=
  match destination 1 x.1 a, destination 3 x.2 b with
  | some i, some j => p (i,j)
  | _, _ => 0


/-- An interval is encoded by the ancestral lengths before and after it. -/
abbrev Run := ℕ × ℕ

def Positioned (n : ℕ) (g : Run) : Prop :=
  3 ≤ n ∧ n ≤ 11 ∧ g.1 + g.2 < n ∧
    ((g.1 = 1 ∧ 1 < g.2) ∨ (1 < g.1 ∧ g.2 = 1))

def DistinctEnds (D : Finset Run) : Prop :=
  ∀ g ∈ D, ∀ h ∈ D, g.1 = h.1 ∨ g.2 = h.2 → g = h

def leftRun (n : ℕ) (g : Run) := if g.1 = 1 then n - g.1 - g.2 else 0
def rightRun (n : ℕ) (g : Run) := if g.2 = 1 then n - g.1 - g.2 else 0

noncomputable def maskLaw (n : ℕ) (x : Layout) (p : Layout → ℝ) (D : Finset Run) : ℝ := by
  classical
  exact if ∀ g ∈ D, Positioned n g then
    alignmentLaw x p (∑ g ∈ D, leftRun n g) (∑ g ∈ D, rightRun n g) else 0

end BalancedDeletion
-- END SHARED DEFINITIONS
