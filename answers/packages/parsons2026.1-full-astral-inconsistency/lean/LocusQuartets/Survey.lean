module

public import LocusQuartets.Targets
public import LocusQuartets.KingmanBoundedCount

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Root Kingman.Bounded

/-- The excess pair slots can include lineages carrying unmarked tips. -/
structure PairExposure where
  slots : Capacity
  count : ℕ
  pair : 2 ≤ count
  enough : count ≤ slots.val

/-- Probability of no merger between the two marked lineages, via
Poissonization of uniform pair draws with unmarked mergers retained. -/
def PairExposure.unresolved (a : PairExposure) (x : ℝ) :=
  untouched a.slots x.toNNReal 2 (fun _ => 1) a.count

theorem PairExposure.unresolved_eq (a : PairExposure) {x : ℝ} (h : 0 ≤ x) :
    a.unresolved x = Real.exp (-x) := by
  rw [unresolved,untouched_const,Real.coe_toNNReal _ h,mul_one]

/-- A conditional law for each part of the lower genealogy omitted
by the focal calculation. Clock events use actual finite-valued reports.
A residual outcome records the entering carriers before root mergers. -/
structure Survey where
  pair₁ : PairExposure
  pair₂ : PairExposure
  plain : Draw Plain
  subtrees : Daughters
  noBirth : Draw (Report 0)
  singleUpper : Draw (Report 1)
  upperRoots : Residual 1
  singleMiddle : Draw (Report 1)
  middleRoots : Residual 1
  ends : Draw (Report 1)
  doubleMiddle : Draw (Report 2)
  doubleRoots : Residual 2
  outside : Draw (Report 2)
  later : ∀ k, Draw (Report k)

variable (a : Survey) (agg : Bool)

/-- Before the shared root the two sides evolve independently.
A single complete cherry has only one resolving pair. -/
def Survey.unresolved (two : Bool) (x : ℝ) :=
  a.pair₁.unresolved x * (if two then a.pair₂.unresolved x else 1)

def Survey.plainTest (two : Bool) (x : ℝ) (s : Split) (f : ℝ → ℝ) :=
  a.unresolved two x * a.plain.run (fun u => u.test false agg s f) +
  (1-a.unresolved two x) * a.plain.run (fun u => u.test true agg s f)

theorem Survey.plain_eq (two : Bool) {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y)
    (s : Split) (f : ℝ → ℝ) :
    a.plainTest agg two (c*y) s f = guardClock (pairsIn two*c) y (fair f) (f (sign s)) := by
  have h : a.unresolved two (c*y) = Real.exp (-(pairsIn two*c)*y) := by
    simp only [unresolved,PairExposure.unresolved_eq _ (mul_nonneg hc.le hy)]
    cases two
    · simp [pairsIn]
    · simp only [ite_true,pairsIn,← Real.exp_add]
      congr 1
      ring
  rw [plainTest,h,Draw.run_const _ _ _ (fun u => u.separate_test agg s f),
    Draw.run_const _ _ _ (fun u => u.together_test agg s f)]
  rfl

/-- Probability that the ordinary clock has no points is its mass at zero. -/
def inspect (c h clear exceptional : ℝ) :=
  let p := Real.exp (-(c*h))*(c*h)^(0:ℕ)/(Nat.factorial 0 : ℝ)
  p*clear + (1-p)*exceptional

theorem inspect_eq (c h clear exceptional : ℝ) :
    inspect c h clear exceptional = guardClock c h clear exceptional := by
  simp [inspect,guardClock]

variable {p : Rates} (t : ℝ) (e : Layout p) (f : ℝ → ℝ)

def Survey.none (p : Rates) (v : View) :=
  match v with
  | .transversal _ s =>
    inspect p.clock (2*t^3) (a.plainTest agg true (p.coal*p.first t) s f)
      (a.noBirth.run fun r => f r.diff)
  | .sisters two =>
    inspect p.clock (p.upper t) (a.plainTest agg two (p.coal*t) .xy f)
      (a.noBirth.run fun r => f r.diff)

def Survey.early (v : View) :=
  match v with
  | .transversal _ s =>
    inspect p.clock (p.height t)
      (commonDraw e a.subtrees agg true true s f (residual a.upperRoots agg f))
      (a.singleUpper.run fun r => f r.diff)
  | .sisters _ => a.singleUpper.run fun r => f r.diff

def Survey.middle (v : View) :=
  match v with
  | .transversal .. =>
    inspect p.clock (p.upper t) (residual a.middleRoots agg f)
      (a.singleMiddle.run fun r => f r.diff)
  | .sisters two =>
    inspect p.clock (p.height t)
      (commonDraw e a.subtrees agg two false .xy f (residual a.middleRoots agg f))
      (a.singleMiddle.run fun r => f r.diff)

def Survey.twice (q : Profile) :=
  inspect p.clock (p.height t)
    (distinctDraw e a.subtrees agg q f (residual a.doubleRoots agg f))
    (a.doubleMiddle.run fun r => f r.diff)

end LocusQuartets.Focal
