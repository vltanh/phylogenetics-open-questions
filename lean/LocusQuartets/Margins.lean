module

public import LocusQuartets.Competition

@[expose] public noncomputable section

namespace LocusQuartets

open Filter Topology
open scoped Classical

theorem Leading.sum {ι : Type*} (D : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ} {j : ℕ}
    (h : ∀ i ∈ D, Leading j (f i) (a i)) :
    Leading j (fun t => ∑ i ∈ D, f i t) (∑ i ∈ D, a i) := by
  unfold Leading
  simp only [Finset.sum_div]
  exact tendsto_finsetSum _ h

namespace Rates

variable {α ι : Type*} [Finite α] {p : Rates} {agg : Bool} {e : Pairs ι α}
    {B T : Geometry.Topology α} {G : Geometry.Topology α → Prop}

theorem sistersTerm_pos (p : Rates) (agg two : Bool) : 0 < p.sistersTerm agg two :=
  mul_pos (pairsIn_bounds two).1 (add_pos p.coal_pos (mul_pos p.birth_pos (sisterBias_pos agg)))

theorem Criterion.positive (hc : p.Criterion agg e B T G) (U : Geometry.Topology α)
    (hu : ¬ G U) (d : ℝ → Frame α → Continuation) :
    ∀ᶠ t in 𝓝[>] 0, 0 < p.margin agg e B t (d t) T U := by
  let D := disagreements T U
  let f := fun (i : Frame α) t => p.contrast t agg (e.view B i) (d t i)
  by_cases h : ∃ i ∈ D, e.Whole i
  · let a := fun i => if e.Whole i then p.sistersTerm agg (e.two i) else 0
    have hl : ∀ i ∈ D, Leading 1 (f i) (a i) := by
      intro i _
      by_cases hi : e.Whole i
      · simp only [f,a,Pairs.view,ite_eq_left hi]
        exact p.sisters_leading agg (fun t => d t i) _
      · simp only [f,a,Pairs.view,ite_eq_right hi]
        exact (p.cross_leading agg (fun t => d t i) _ _).lower (by decide)
    refine (Leading.sum D hl).eventually_pos (Finset.sum_pos' ?_ ?_)
    · intro i _
      unfold a
      split
      · exact (p.sistersTerm_pos _ _).le
      · exact le_rfl
    · obtain ⟨i,hi,hw⟩ := h
      exact ⟨i,hi,by simpa only [a,ite_eq_left hw] using p.sistersTerm_pos agg (e.two i)⟩
  · push Not at h
    have hl : ∀ i ∈ D, Leading 2 (f i) (p.second agg e B i) := by
      intro i hi
      simp only [f,Pairs.view,ite_eq_right (h i hi)]
      exact p.cross_leading agg (fun t => d t i) _ _
    refine (Leading.sum D hl).eventually_pos (Finset.sum_pos' ?_ ?_)
    · intro i hi
      exact hc.2.1 i (mem_disagreements.mp hi).1 (h i hi)
    · obtain ⟨i,hi,hw⟩ := hc.2.2 U hu
      exact ⟨i,hi,hw.resolve_left (h i hi)⟩

theorem Criterion.common_window (hc : p.Criterion agg e B T G) :
    ∀ᶠ t in 𝓝[>] 0, ∀ U, ¬G U → ∀ d, 0 < p.margin agg e B t d T U := by
  rw [eventually_all]
  intro U
  by_cases hu : G U
  · exact Eventually.of_forall fun _ h => (h hu).elim
  · exact (uniform_eventually (hc.positive U hu)).mono fun _ hd _ => hd

end Rates

end LocusQuartets
