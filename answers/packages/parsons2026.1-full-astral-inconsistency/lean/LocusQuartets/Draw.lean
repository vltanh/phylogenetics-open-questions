module

public import LocusQuartets.Competition
public import LocusQuartets.KingmanPhysical
public import LocusQuartets.KingmanFair
public import LocusQuartets.RootCopyScore
public import LocusQuartets.TailWindow

@[expose] public noncomputable section

namespace LocusQuartets

open Root

/-- Conditional on finitely many proposals, any experiment retaining
only the discrete forests and tags has finite support. -/
structure Draw (α : Type) where
  n : ℕ
  value : Fin n → α
  mass : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Draw

variable {α : Type} (d : Draw α) {k : ℕ}

def run (g : α → ℝ) := ∑ i, d.mass i * g (d.value i)

theorem run_const (g : α → ℝ) (c : ℝ) (h : ∀ a, g a = c) : d.run g = c := by
  simp only [run,h,← Finset.sum_mul,d.total,one_mul]

def menu (q : α → Menu k) : Menu k where
  mass r := d.run fun a => (q a).mass r
  nonneg r := Finset.sum_nonneg fun i _ => mul_nonneg (d.nonneg i) ((q _).nonneg r)
  total := by
    rw [show (∑ r, d.run fun a => (q a).mass r) =
        ∑ i, d.mass i * ∑ r, (q (d.value i)).mass r by
          simp only [run,Finset.mul_sum]; rw [Finset.sum_comm]]
    simp only [Menu.total,mul_one,d.total]

theorem run_menu (q : α → Menu k) (f : ℝ → ℝ) :
    (d.menu q).run f = d.run fun a => (q a).run f := by
  simp only [Menu.run,menu,run,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem cycle_menu (q : α → Menu k) (f : ℝ → ℝ) :
    (d.menu q).cycle f = d.run fun a => (q a).cycle f := by
  simp only [Menu.cycle,menu,run,Finset.sum_mul,Finset.mul_sum,mul_assoc,
    Finset.sum_div,← mul_div_assoc]
  rw [Finset.sum_comm]

def point (a : α) : Draw α where
  n := 1
  value _ := a
  mass _ := 1
  nonneg _ := zero_le_one
  total := by simp

end Draw

/-- The contents of an unexposed stratum may be sampled as actual
reports. A support point gives a degenerate menu. -/
def Report.pure {k : ℕ} (r : Report k) : Menu k where
  mass x := if r = x then 1 else 0
  nonneg x := by split <;> norm_num
  total := by simp

theorem Report.pure_run {k : ℕ} (r : Report k) (f : ℝ → ℝ) : r.pure.run f = f r.diff := by
  simp [Menu.run,pure]

theorem Draw.report {k : ℕ} (d : Draw (Report k)) (f : ℝ → ℝ) :
    d.run (fun r => f r.diff) = (d.menu Report.pure).run f := by
  simp only [Draw.run_menu,Report.pure_run]

/-- A realization on which at most one focal block is disturbed. The
assignment remembers which entering lineage bears each surviving copy of
the exceptional species. Its position is called x, with the other three
positions ordered by their partners in the two splits under comparison. -/
structure Isolated (k : ℕ) where
  pattern : Pattern
  m : ℕ
  i : ℕ
  j : ℕ
  l : ℕ
  free : Kingman.Ordinary pattern m i j l
  n : ℕ
  live : Slots.Population n
  reached : Slots.Reachable n k live
  species : Fin n
  assign : Fin (Slots.copies species live) → ℕ
  fibers : Finset.univ.image assign = Kingman.carriers pattern m

namespace Isolated

variable {k : ℕ} (a : Isolated k) (agg : Bool)

def tally := Kingman.copyScore a.pattern a.m a.i a.j a.l (Kingman.multiplicity a.assign) agg

def test (f : ℝ → ℝ) :=
  pairEval (fun t => f ((a.tally agg .xy t : ℝ) - a.tally agg .xz t)) (size a.m) (initial a.m)

/-- Pair-merger enumeration gives the cyclic law with the same copy
assignment used in all three scores. -/
theorem cyclic : ∃ r : Menu k, ∀ f, r.cycle f = a.test agg f := by
  obtain ⟨r,hr⟩ := a.free.assigned_menu a.reached a.species a.assign a.fibers agg
  refine ⟨r,fun f => (hr f).2.trans ?_⟩
  exact Kingman.testScores_pairEval a.free.pos _ _ _ _

end Isolated

abbrev Residual (k : ℕ) := Draw (Option (Isolated k))

/-- A missing mark gives contrast zero. When all marks are present,
use the realized forest and sample the root by successive pair mergers. -/
def residual {k : ℕ} (b : Residual k) (agg : Bool) (f : ℝ → ℝ) :=
  b.run fun r => match r with
    | none => f 0
    | some a => a.test agg f

theorem residual_cycle {k : ℕ} (b : Residual k) (agg : Bool) :
    ∃ r : Menu k, ∀ f, residual b agg f = r.cycle f := by
  choose q hq using fun a : Isolated k => a.cyclic agg
  let e : Report k := ⟨0,0,0⟩
  refine ⟨b.menu (fun a => a.elim e.pure q),fun f => ?_⟩
  rw [residual,Draw.cycle_menu]
  apply congrArg b.run
  funext r
  cases r with
  | some a => exact (hq a f).symm
  | none =>
    simp [Menu.cycle,e,Report.pure,ite_mul,← Finset.sum_div]
    ring

end LocusQuartets
