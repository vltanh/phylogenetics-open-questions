module

public import LocusQuartets.Survey
public import LocusQuartets.ProductProjection

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Root MeasureTheory

variable {p : Rates} (e : Layout p) (a : Survey) (agg : Bool) (t : ℝ)

/-- Integrate the ordered proposal times conditional on the count. -/
def windowMass (p : Rates) (t : ℝ) (k : ℕ) (x d : ℝ) :=
  orderedMass p.rate (p.height t) x k (x+d)

def Survey.singleTest (v : View) (f : ℝ → ℝ) :=
  windowMass p t 1 0 (p.first t) * a.early agg t e f v +
  windowMass p t 1 (p.upper t) t * a.middle agg t e f v +
  (windowMass p t 1 (p.first t) (2*t^3) +
    windowMass p t 1 (p.upper t + t) (t^3)) * a.ends.run (fun r => f r.diff)

def Survey.doubleTest (v : View) (f : ℝ → ℝ) :=
  match v with
  | .transversal q _ =>
    let h := windowMass p t 2 (p.upper t) t
    h * a.twice agg t e f q + (1-h) * a.outside.run (fun r => f r.diff)
  | .sisters _ => a.outside.run fun r => f r.diff

/-- A procedure at the level of the exposed genealogy. First draw the
proposal count, then integrate the windows, assigned birth slots, pair
draws, conditional daughter trees and ancestral mergers. -/
def Survey.conditional (v : View) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => a.none agg t f p v
  | 1 => a.singleTest e agg t v f
  | 2 => a.doubleTest e agg t v f
  | k+3 => (a.later (k+3)).run fun r => f r.diff

def Survey.run (v : View) (f : ℝ → ℝ) (k : ℕ) :=
  proposals (p.rate * p.height t) k * a.conditional e agg t v f k

theorem single_mass (ht : 0 < t) (p : Rates) (x d : ℝ) :
    proposals (p.load t) 1 * windowMass p t 1 x d = p.single t (p.window x d) := by
  rw [Rates.load,windowMass,proposal_window p.rate_pos (p.height_pos ht),Rates.single,
    Rates.window,Rates.load]
  norm_num [neg_mul]

theorem double_mass (ht : 0 < t) (p : Rates) :
    proposals (p.load t) 2 * windowMass p t 2 (p.upper t) t = p.both t := by
  rw [Rates.load,windowMass,proposal_window p.rate_pos (p.height_pos ht),Rates.both,
    Rates.middle,Rates.window,Rates.load]
  norm_num [neg_mul]

/-- A common continuation works for every test function and view. The
assignment of the designated slots has no effect on the result. -/
theorem Survey.project (ht : 0 < t) : ∃ d : Continuation, ∀ v f k,
    a.run e agg t v f k = p.stratum t agg v d f k := by
  obtain ⟨u,hu⟩ := residual_cycle a.upperRoots agg
  obtain ⟨m,hm⟩ := residual_cycle a.middleRoots agg
  obtain ⟨w,hw⟩ := residual_cycle a.doubleRoots agg
  refine ⟨⟨a.noBirth.menu Report.pure,a.singleUpper.menu Report.pure,u,
    a.singleMiddle.menu Report.pure,m,a.ends.menu Report.pure,
    a.doubleMiddle.menu Report.pure,w,a.outside.menu Report.pure,
    fun k => (a.later k).menu Report.pure⟩,?_⟩
  intro v f k
  rw [run, ← Rates.load]
  match k with
  | 0 =>
    cases v <;> simp only [conditional,none,inspect_eq,
      plain_eq _ _ _ p.coal_pos (p.first_nonneg t),plain_eq _ _ _ p.coal_pos ht.le,
      Draw.report,Rates.stratum,Rates.zeroRow]
    all_goals rfl
  | 1 =>
    rw [conditional,singleTest,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,
      mul_add, single_mass t ht,single_mass t ht,single_mass t ht,single_mass t ht]
    have he : ∀ x y, p.single t x + p.single t y = p.single t (x+y) :=
      fun x y => (mul_add _ _ _).symm
    rw [he]
    cases v <;> simp only [early,middle,inspect_eq,commonDraw_eq,hu,hm,Draw.report,
      Rates.stratum,Rates.earlyRow,Rates.middleRow]
    all_goals rfl
  | 2 =>
    cases v with
    | sisters two => simp only [conditional,doubleTest,Draw.report,Rates.stratum,Rates.doubleRow]
    | transversal q s =>
      rw [conditional,doubleTest,mul_add,← mul_assoc,← mul_assoc,mul_sub,mul_one,
        double_mass t ht,twice,inspect_eq,distinctDraw_eq,hw,Draw.report,Draw.report]
      rfl
  | k+3 => simp only [conditional,Draw.report,Rates.stratum]

end LocusQuartets.Focal
