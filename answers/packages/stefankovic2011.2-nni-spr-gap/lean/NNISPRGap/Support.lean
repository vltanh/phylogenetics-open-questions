module

public import NNISPRGap.Model
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 10** (`lem:integrate`). Uniform positive prior mass by compactness. -/
theorem interior_boxes {E : Type} [Fintype E] {μ : Measure (E → ℝ)} [IsFiniteMeasure μ]
    (h : fullSupport μ) {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) :
    ∃ v : ℝ, 0 < v ∧ ∀ a, legal a → v ≤ μ.real (box a r) := by
  let C := {a : E → ℝ | legal a}
  -- The interval from l to u is the closed middle third in each coordinate.
  let l (a : C) (e : E) := r * a.val e + (1-r)/4
  let u (a : C) (e : E) := r * a.val e + (1-r)/2
  have hpos (a : C) : 0 < μ.real (Set.Icc (l a) (u a)) := by
    apply h
    intro e
    dsimp [l, u]
    have hlo := mul_nonneg hr.1 (a.property e).1
    have hhi := mul_le_mul_of_nonneg_left (a.property e).2 hr.1
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [hlo, hhi, hr.2]
  let U (a : C) : Set (E → ℝ) :=
    ⋂ e, {b | r * b e < l a e} ∩ {b | u a e < r * b e + (1-r) * (3/4)}
  have hopen (a : C) : IsOpen (U a) := by
    refine isOpen_iInter_of_finite fun e => ?_
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt continuous_const (by fun_prop))
  have hcover : C ⊆ ⋃ a, U a := by
    intro a ha
    refine Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Set.mem_iInter.mpr (fun e => ?_)⟩
    constructor <;> simp only [Set.mem_ofPred_eq, l, u] <;> linarith only [hr.2]
  have hc : IsCompact C := by
    simpa [C, Set.pi, legal] using
      isCompact_univ_pi (s := fun _ : E => Set.Icc (0:ℝ) (3/4)) (fun _ => isCompact_Icc)
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hopen hcover
  have hz : (0 : E → ℝ) ∈ C := fun _ => by norm_num
  obtain ⟨z, hzs, _⟩ := Set.mem_iUnion₂.mp (hs hz)
  obtain ⟨a, _, hmin⟩ := s.exists_min_image (fun b => μ.real (Set.Icc (l b) (u b))) ⟨z, hzs⟩
  refine ⟨_, hpos a, fun b hb => ?_⟩
  obtain ⟨c, hcs, hbc⟩ := Set.mem_iUnion₂.mp (hs hb)
  apply (hmin c hcs).trans
  refine measureReal_mono ?_
  have hedge := Set.mem_iInter.mp hbc
  exact Set.Icc_subset_Icc (fun e => (hedge e).1.le) (fun e => (hedge e).2.le)

end NNISPRGap
