module

public import LocusQuartets.Design
public import LocusQuartets.Sample

@[expose] public noncomputable section

namespace LocusQuartets

open LocusQuartets.Frame
open Filter Topology MeasureTheory
open scoped Classical

variable {α ι Ω : Type*} [Finite α]

/-- Each frame compares one pair of incompatible species splits. -/
def disagreements (T U : Geometry.Topology α) : Finset (Frame α) :=
  Finset.univ.filter fun f => f.Shows T ∧ (cross f).Shows U

theorem mem_disagreements {T U : Geometry.Topology α} {f : Frame α} :
    f ∈ disagreements T U ↔ f.Shows T ∧ (cross f).Shows U := by simp [disagreements]

theorem scores_sub (W : ℕ → Ω → Weights α) (ω : Ω) (m : ℕ)
    (T U : Geometry.Topology α) :
    scores W ω m T - scores W ω m U =
      2 * ∑ f ∈ disagreements T U, sampleMean (difference W f) ω m := by
  rw [scores,objective_sub,disagreements, Finset.sum_filter]
  simp only [sampleMean,difference,Finset.sum_sub_distrib,sub_div,weight,average]

theorem exists_optimal (L : Geometry.Topology α → ℝ) (T : Geometry.Topology α) :
    ∃ U, Optimal L U := by
  let := Fintype.ofFinite (Geometry.Topology α)
  obtain ⟨U,_,hu⟩ := Finset.exists_max_image Finset.univ L ⟨T,Finset.mem_univ _⟩
  exact ⟨U,fun V => hu V (Finset.mem_univ _)⟩

variable [MeasurableSpace Ω]

namespace Rates

variable (p : Rates) (agg : Bool) (e : Pairs ι α) (B : Geometry.Topology α)

def margin (t : ℝ) (d : Frame α → Continuation) (T U : Geometry.Topology α) :=
  ∑ f ∈ disagreements T U, p.contrast t agg (e.view B f) (d f)

def second (f : Frame α) := p.crossTerm agg (e.profile f) (f.split B)

/-- The two orders of positive separation. A missing sister pair is
decisive at order t. The other comparisons are made at order t². -/
def Criterion (T : Geometry.Topology α) (G : Geometry.Topology α → Prop) :=
  e.Keeps T ∧
  (∀ f : Frame α, f.Shows T → ¬e.Whole f → 0 ≤ p.second agg e B f) ∧
  (∀ U, ¬G U → ∃ f ∈ disagreements T U, e.Whole f ∨ 0 < p.second agg e B f)

end Rates

theorem Menu.inhabited (k : ℕ) : Nonempty (Menu k) := by
  let r : Report k := ⟨0,0,0⟩
  exact ⟨⟨fun x => if x = r then 1 else 0,fun _ => by split <;> norm_num,by simp⟩⟩

instance : Nonempty Continuation :=
  let m := fun k => Classical.choice (Menu.inhabited k)
  ⟨⟨m 0,m 1,m 1,m 1,m 1,m 1,m 2,m 2,m 2,m⟩⟩

/-- If an estimate holds along every assignment of the conditional
distributions, then a common neighborhood works for every distribution. -/
theorem uniform_eventually {δ : Type*} [Nonempty δ] {P : ℝ → δ → Prop}
    (h : ∀ d : ℝ → δ, ∀ᶠ t in 𝓝[>] 0, P t (d t)) :
    ∀ᶠ t in 𝓝[>] 0, ∀ d, P t d := by
  let bad : ℝ → δ := fun t =>
    if he : ∃ d, ¬P t d then he.choose else Classical.arbitrary _
  filter_upwards [h bad] with t ht
  by_contra! he
  apply he.choose_spec
  simpa only [bad,dite_eq_left he] using ht

end LocusQuartets
