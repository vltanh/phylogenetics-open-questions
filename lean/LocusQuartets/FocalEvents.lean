module

public import LocusQuartets.Process

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Root

/-- Inputs for the exposed histories at s = 2t³. A residual forest
contains either a missing mark or three free ancestral marks. -/
structure Visible where
  left : PairExposure
  right : PairExposure
  plain : Draw Plain
  subtrees : Daughters
  one : Residual 1
  two : Residual 2

namespace Visible

variable {p : Rates} (a : Visible) (e : Layout p) (agg : Bool) (t : ℝ)
    (b : ∀ k, Draw (Report k))

/-- For each count one can pool all the remaining histories. -/
def fill : Survey :=
  ⟨a.left,a.right,a.plain,a.subtrees,b 0,b 1,Draw.point none,b 1,a.one,
    b 1,b 2,a.two,b 2,b⟩

/-- Test after drawing the exposed input for the no-proposal event.
When a quartet is transversal each focal lineage is separate. -/
def initial (v : View) (f : ℝ → ℝ) :=
  match v with
  | .transversal _ s => a.plain.run fun u => u.test false agg s f
  | .sisters two =>
    let x := p.coal*t
    let q := a.left.unresolved x * if two then a.right.unresolved x else 1
    q * a.plain.run (fun u => u.test false agg .xy f) +
      (1-q) * a.plain.run (fun u => u.test true agg .xy f)

/-- Only the following histories are inspected. At count zero require
silence on the root branches. At count one require a middle proposal,
and silence on the root branches for a transversal or on the whole
tree for a complete cherry. At count two inspect transversals only,
requiring two middle proposals and silence on the whole tree. -/
def exposed (v : View) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => proposals (p.load t) 0 * Real.exp (-p.clock*p.upper t) *
      a.initial (p := p) agg t v f
  | 1 => proposals (p.load t) 1 * windowMass p t 1 (p.upper t) t *
    match v with
    | .transversal .. => Real.exp (-p.clock*p.upper t) * residual a.one agg f
    | .sisters two => Real.exp (-p.clock*p.height t) *
        commonDraw e a.subtrees agg two false .xy f (residual a.one agg f)
  | 2 =>
    match v with
    | .transversal q _ => proposals (p.load t) 2 * windowMass p t 2 (p.upper t) t *
        Real.exp (-p.clock*p.height t) *
        distinctDraw e a.subtrees agg q f (residual a.two agg f)
    | .sisters _ => 0
  | _+3 => 0

private theorem no_early (hp : p.u = 0) : windowMass p t 1 0 (p.first t) = 0 := by
  simp [windowMass,orderedMass_eq,Rates.first,hp]

private theorem separate (hp : p.u = 0) (s : Split) (f : ℝ → ℝ) :
    (a.fill b).plainTest agg true (p.coal*p.first t) s f =
    a.plain.run fun u => u.test false agg s f := by
  simp [Rates.first,hp,Survey.plainTest,Survey.unresolved,PairExposure.unresolved_eq _ le_rfl,fill]

private theorem linear (hp : p.u = 0) (v : View) (k : ℕ) :
    ∃ c : ℝ, ∀ f, (a.fill b).run e agg t v f k =
      a.exposed e agg t v f k + c * (b k).run (fun r => f r.diff) := by
  match k with
  | 0 =>
    refine ⟨proposals (p.load t) 0 * (1-Real.exp (-p.clock*p.upper t)),fun f => ?_⟩
    cases v with
    | transversal q s =>
      have h : 2*t^3 = p.upper t := by simp [Rates.upper,Rates.first,hp]
      rw [Survey.run,Survey.conditional,Survey.none,h,inspect_eq,a.separate agg t b hp]
      simp only [guardClock,exposed,initial,fill,Rates.load]
      ring
    | sisters two =>
      simp only [Survey.run,Survey.conditional,Survey.none,inspect_eq,guardClock,exposed,initial,
        Survey.plainTest,Survey.unresolved,fill,Rates.load]
      ring
  | 1 =>
    let d := match v with
      | .transversal .. => p.upper t
      | .sisters _ => p.height t
    refine ⟨proposals (p.load t) 1 * (windowMass p t 1 (p.upper t) t * (1-Real.exp (-p.clock*d)) +
      (windowMass p t 1 (p.first t) (2*t^3) + windowMass p t 1 (p.upper t+t) (t^3))),?_⟩
    intro f
    cases v <;> simp only [Survey.run,Survey.conditional,Survey.singleTest,no_early t hp,zero_mul,
      Survey.middle,inspect_eq,guardClock,exposed,fill,Rates.load,d] <;> ring
  | 2 =>
    cases v with
    | sisters two =>
      refine ⟨proposals (p.load t) 2,fun f => ?_⟩
      simp only [Survey.run,Survey.conditional,Survey.doubleTest,exposed,fill,zero_add,Rates.load]
    | transversal q s =>
      refine ⟨proposals (p.load t) 2 *
        (1-windowMass p t 2 (p.upper t) t * Real.exp (-p.clock*p.height t)),fun f => ?_⟩
      simp only [Survey.run,Survey.conditional,Survey.doubleTest,Survey.twice,inspect_eq,
        guardClock,exposed,fill,Rates.load]
      ring
  | k+3 =>
    refine ⟨proposals (p.load t) (k+3),fun f => ?_⟩
    simp only [Survey.run,Survey.conditional,exposed,fill,zero_add,Rates.load]

theorem complete (hp : p.u = 0) (ht : 0 < t) (v : View) (k : ℕ) (f : ℝ → ℝ) :
    (a.fill b).run e agg t v f k = a.exposed e agg t v f k +
      (proposals (p.load t) k - a.exposed e agg t v 1 k) * (b k).run (fun r => f r.diff) := by
  obtain ⟨c,hc⟩ := a.linear e agg t b hp v k
  obtain ⟨d,hd⟩ := (a.fill b).project e agg t ht
  have he := hc 1
  rw [hd,p.stratum_one,(b k).run_const (fun r => (1 : ℝ → ℝ) r.diff) 1 (fun _ => rfl),mul_one] at he
  rw [show proposals (p.load t) k - a.exposed e agg t v 1 k = c by linarith,hc]

end Visible
end LocusQuartets.Focal
