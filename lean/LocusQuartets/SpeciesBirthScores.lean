module

public import LocusQuartets.SpeciesBirthLaw

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open Kingman.Bounded
open Root (score birth lineages Split)

namespace Mother

variable (a : SharedBirth) (agg : Bool)

/-- With three affected species every vote anchored at the ancestral
population is maternal. With two, there are at most four copy choices. -/
theorem root_bound {g : Root.Tree} (hg : g.On a.m) (s : Split) :
    score (birth a.S) agg s g 0 1 ≤ 4 := by
  by_cases h : 2 ∈ lineages a.S ∨ 3 ∈ lineages a.S
  · rw [Root.Birth.maternal_eq a.includes hg a.left a.right (.inr h)]
    exact (Root.score_bound hg).trans ((Root.copies_bound _ _).trans (by simp only [Root.Birth.maternal]; decide))
  have h₁ := (Root.mem_lineages _ _).mp a.left
  have h₂ := (Root.mem_lineages _ _).mp a.right
  have h₃ := mt (Root.mem_lineages _ _).mpr (not_or.mp h).1
  have h₄ := mt (Root.mem_lineages _ _).mpr (not_or.mp h).2
  apply (Root.score_bound hg).trans
  apply (Root.copies_bound _ _).trans
  simp only [birth,Root.Birth.carriers,h₁,h₂,h₃,h₄,↓reduceIte]
  decide

/-- The opponent is recorded in the second column of the report. -/
def column : Split → Split
  | .xy => .xy
  | .xz => a.other
  | .xw => if a.other = .xz then .xw else .xz

/-- The daughter vote, when eligible, increments one entry of the scores
on the same maternal genealogy. -/
def tally (vote b : Split) (g : Root.Tree) : ℕ :=
  score (birth a.S) agg (column a b) g 0 1 +
    if Root.Birth.eligible a.S g ∧ vote = b then 1 else 0

theorem tally_bound (v : Split) : Kingman.BoundedReport a.m 1 (tally a agg v) := by
  intro g hg s
  have h := root_bound a agg hg (column a s)
  unfold tally
  split <;> omega

def response (v : Split) (F : ℝ → ℝ) (g : Root.Tree) :=
  F ((tally a agg v .xy g : ℝ) - tally a agg v .xz g)

def test (v : Split) (F : ℝ → ℝ) := ancestral a.m (response a agg v F)

theorem test_law (v : Split) : ReportLaw 1 (test a agg v) :=
  ⟨_,Kingman.reportMenu_run (Root.Birth.positive a.includes) (tally_bound a agg v)⟩

theorem at_tree (F : ℝ → ℝ) (g : Root.Tree) :
    let q := signal a.labels a.deadline a.daughter a.other
    a.atTree agg g F = q * response a agg .xy F g +
      (1-q) * ((response a agg .xy F g + response a agg .xz F g + response a agg .xw F g) / 3) := by
  simp only [SharedBirth.atTree]
  cases h : Root.Birth.eligible a.S g
  · simp [h,response,tally,column]
    ring
  · simp only [ite_true,conditional_law _ _ _ a.alternative,fair]
    simp [response,tally,column,h]
    ring_nf

private theorem ancestral_linear (m : ℕ) (U V W : Root.Tree → ℝ) (q : ℝ) :
    ancestral m (fun g => q * U g + (1-q) * ((U g + V g + W g) / 3)) =
      q * ancestral m U + (1-q) * ((ancestral m U + ancestral m V + ancestral m W) / 3) := by
  unfold ancestral
  generalize Root.histories (Root.size m - 1) m = L
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.map_cons,List.sum_cons,add_div] at ih ⊢
    linear_combination ih

theorem shared_law : ReportLaw 1 (a.run agg) := by
  have hn := signal_nonneg a.labels a.deadline a.daughter a.alternative
  have hu : signal a.labels a.deadline a.daughter a.other ≤ 1 := by
    rw [signal,div_le_iff₀ (mass_pos _ _ _),one_mul]
    exact weighted_le_mass _ _ _ a.alternative
  apply (ReportLaw.choose hn hu (test_law a agg .xy)
    (ReportLaw.equal (test_law a agg .xy) (test_law a agg .xz) (test_law a agg .xw))).congr
  intro F
  simp only [test,← ancestral_linear]
  change _ = ancestral a.m (fun g => a.atTree agg g F)
  simp only [at_tree]

end Mother

theorem quiet_report (q : Quiet) (agg : Bool) : ReportLaw 1 (q.run agg) := by
  cases q with
  | ordinary d => exact ReportLaw.cycle d
  | shared a => exact Mother.shared_law a agg

variable {α : Type*} [DecidableEq α] [Finite α] {B : Full α} {f : Frame α}

theorem Clock.quiet_report (p : Clock B) (hf : f.Shows B.topology) (agg : Bool) :
    ReportLaw 1 (p.quiet hf agg) := by
  obtain ⟨μ,_,q,hm,hq⟩ := p.quiet_mixture hf agg
  have : MeasureTheory.IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_iff_real.mpr hm
  exact (ReportLaw.integrate (μ := μ) (fun x => (q x).run agg)
    (fun x => LocusQuartets.Species.quiet_report (q x) agg) (fun F => (hq F).1)).congr (fun F => (hq F).2.symm)

theorem Clock.one_report (p : Clock B) (hf : f.Shows B.topology) (agg : Bool)
    (d : LocusQuartets.Draw (Report 1)) : ReportLaw 1 (p.oneRow hf agg d) := by
  have h₁ := (Real.exp_pos (-p.ordinary*B.tree.height)).le
  have h₂ : Real.exp (-p.ordinary*B.tree.height) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr p.exposure_ge)
  exact ReportLaw.choose h₁ h₂ (p.quiet_report hf agg) ⟨d.menu Report.pure,
    fun F => (d.report F).symm⟩

end LocusQuartets.Species
