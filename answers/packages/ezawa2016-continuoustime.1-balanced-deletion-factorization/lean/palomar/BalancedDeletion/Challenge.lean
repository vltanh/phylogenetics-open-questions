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

theorem layout_code :
    (∀ x y : Layout, layoutLength x = layoutLength y → x = y) ∧
    (∀ n : Fin 12, 3 ≤ n.val → ∃ x : Layout, layoutLength x = n.val) ∧
    (∀ (r : Region) (b : Bool), layoutLength (none,r) =
      layoutLength (some b,r) + cutSize (some b) ∧
      layoutLength (r,none) = layoutLength (r,some b) + 3*cutSize (some b)) := by
  sorry

theorem cut_unit (e : ℝ) (r : Region) : ∑ b, cutRate e r b = 1 := by
  sorry

theorem cut_positive (e : ℝ) (hl : -1 < e) (hu : e < 1) (r : Region) (b : Bool) :
    0 < cutRate e r b ∧ 0 < cutRate (-e) r b := by
  sorry

theorem cut_nonlocal (e : ℝ) (he : e ≠ 0) : ¬ RateLocal e := by
  sorry

theorem layout_increment (e : ℝ) (r : Region) (b : Bool) :
    layoutExit e (some b, r) - layoutExit e (none, r) = -1 ∧
    layoutExit e (r, some b) - layoutExit e (r, none) = -1 := by
  sorry

theorem order_cancellation (e : ℝ) (i j : Bool) :
    cutRate e none i * cutRate (-e) (some i) j +
      cutRate (-e) none j * cutRate e (some j) i =
      2 * cutRate e none i * cutRate (-e) none j := by
  sorry

theorem layout_forward (e : ℝ) (x : Layout) : LayoutSolution e x (fun t => layoutLaw e t x) := by
  sorry

theorem layout_unique (e : ℝ) (x : Layout) (p q : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (hq : LayoutSolution e x q) : p = q := by
  sorry

theorem layout_normalized (e t : ℝ) (x : Layout) :
    ∑ y, layoutLaw e t x y = 1 := by
  sorry

theorem layout_nonneg (e t : ℝ) (hl : -1 < e) (hu : e < 1) (ht : 0 ≤ t)
    (x y : Layout) : 0 ≤ layoutLaw e t x y := by
  sorry

theorem layout_diagonal (e t : ℝ) (x : Layout) :
    layoutLaw e t x x = Real.exp (-(layoutExit e x)*t) := by
  sorry

theorem layout_factorization (e t : ℝ) (x y : Layout) :
    layoutLaw e t x y = layoutLaw e t x x *
      (layoutLaw e t x (y.1,x.2) / layoutLaw e t x x) *
      (layoutLaw e t x (x.1,y.2) / layoutLaw e t x x) := by
  sorry

theorem uniform_counterexample (e : ℝ) (hl : -1 < e) (hu : e < 1) (he : e ≠ 0) :
    ¬ RateLocal e ∧
    (∀ r b, 0 < cutRate e r b ∧ 0 < cutRate (-e) r b) ∧
    (∀ x, LayoutSolution e x (fun t => layoutLaw e t x)) ∧
    (∀ x p, LayoutSolution e x p → ∀ t y, p t y = p t x *
      (p t (y.1,x.2) / p t x) * (p t (x.1,y.2) / p t x)) := by
  sorry

theorem alignment_product (e : ℝ) (x : Layout) (p : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (t : ℝ) (a b : ℕ) :
    alignmentLaw x (p t) a b = alignmentLaw x (p t) 0 0 *
      (alignmentLaw x (p t) a 0 / alignmentLaw x (p t) 0 0) *
      (alignmentLaw x (p t) 0 b / alignmentLaw x (p t) 0 0) := by
  sorry

theorem double_deletion (e t : ℝ) (ht : 0 < t) (i j : Bool) :
    alignmentLaw (none,none) (layoutLaw e t (none,none))
      (cutSize (some i)) (3*cutSize (some j)) =
        (1-Real.exp (-t))^2/4 ∧ 0 < (1-Real.exp (-t))^2/4 := by
  sorry

theorem mask_product (n : ℕ) (e : ℝ) (x : Layout) (p : ℝ → Layout → ℝ)
    (hp : LayoutSolution e x p) (t : ℝ) (D : Finset Run) (hd : DistinctEnds D) :
    maskLaw n x (p t) D = p t x * ∏ g ∈ D, (maskLaw n x (p t) {g} / p t x) := by
  sorry

theorem inert_layout (e t : ℝ) (n : ℕ) (hn : n < 3 ∨ 11 < n) (D : Finset Run) :
    maskLaw n (some false,some false) (layoutLaw e t (some false,some false)) D =
      if D = ∅ then 1 else 0 := by
  sorry

end BalancedDeletionChallenge
