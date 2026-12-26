module
public import RateHull.Lake
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RateHull
open Finset
open scoped Classical

theorem atomic {R D : Type} [Fintype D] (f : R → D → ℝ) (v : D → ℝ) :
    v ∈ convexHull ℝ (Set.range f) ↔
      ∃ (I : Type) (_ : Fintype I) (r : I → R) (w : I → ℝ),
        Fintype.card I ≤ Fintype.card D + 1 ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • f (r i) = v := by
  constructor
  · intro point
    obtain ⟨I,inst,z,w,hz,indep,pos,mass,rep⟩ := eq_pos_convex_span_of_mem_convexHull point
    have h : ∀ i, ∃ r, f r = z i := fun i => hz (Set.mem_range_self i)
    choose r hr using h
    refine ⟨I,inst,r,w,?_,pos,mass,by simp only [hr,rep]⟩
    have b := indep.card_le_finrank_succ
    have c := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_pi] at c
    omega
  · rintro ⟨I,inst,r,w,_,pos,mass,rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => (pos i).le) mass
      (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self _))

theorem expectation {R D : Type} [MeasurableSpace R] [Fintype D]
    (f : R → D → ℝ) (μ : MeasureTheory.Measure R) [MeasureTheory.IsProbabilityMeasure μ]
    (int : MeasureTheory.Integrable f μ)
    (closed : IsClosed (convexHull ℝ (Set.range f))) :
    ∃ (I : Type) (_ : Fintype I) (r : I → R) (w : I → ℝ),
      Fintype.card I ≤ Fintype.card D + 1 ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • f (r i) = ∫ a, f a ∂μ := by
  apply (atomic f _).mp
  exact (convex_convexHull ℝ _).integral_mem closed
    (Filter.Eventually.of_forall fun i => subset_convexHull ℝ _ (Set.mem_range_self i)) int

theorem sharp {X Y Z : Type} (obs : X → Y) (goal : X → Z) (out : Y → Set Z) :
    (∀ x, goal x ∈ out (obs x)) ↔ ∀ y, compatible obs goal y ⊆ out y := by
  constructor
  · rintro cover _ _ ⟨x,h,rfl⟩
    exact (show obs x = _ from h) ▸ cover x
  · exact fun cover x => cover (obs x) ⟨x,rfl,rfl⟩

theorem uniform {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] [MetricSpace Z] (obs : X → Y) (goal : X → Z)
    (co : Continuous obs) (cg : Continuous goal) (y : Y) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, dist (obs x) y < δ →
      ∃ z ∈ compatible obs goal y, dist (goal x) z < ε := by
  let s := {x | ∀ z ∈ compatible obs goal y, ε ≤ dist (goal x) z}
  have cl : IsClosed s := by
    simp only [s, Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le continuous_const (cg.dist continuous_const)
  by_cases h : s.Nonempty
  · obtain ⟨a,ha,small⟩ := cl.isCompact.exists_isMinOn h (co.dist (continuous_const (y := y))).continuousOn
    refine ⟨dist (obs a) y,dist_pos.mpr ?_,?_⟩
    · intro e
      have p := ha (goal a) ⟨a,e,rfl⟩
      exact pos.not_ge (by simpa using p)
    · intro x hx
      by_contra! bad
      exact hx.not_ge (small (show x ∈ s from bad))
  · refine ⟨1,one_pos,?_⟩
    intro x _
    by_contra! bad
    exact h ⟨x,bad⟩

end RateHull
