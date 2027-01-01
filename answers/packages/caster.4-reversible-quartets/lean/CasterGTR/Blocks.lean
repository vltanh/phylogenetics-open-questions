module

public import CasterGTR.GroupedObstruction
public import CasterGTR.Classification

/-! # When the states form several communicating classes -/

@[expose] public noncomputable section

open Filter Topology Phylogenetics Finset MeasureTheory CasterGTR.History
open scoped ENNReal
open scoped Classical

namespace CasterGTR

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

/-- If no two equally fast modes are independent on one class, every
given comparison can be tested at a regular ancestral rate chosen for
that comparison. The terminal rates are common to all comparisons. -/
theorem class_adverse_means (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q) (hs : ¬ VisibleRate Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ v : Leaves → ℝ, (∀ i, v i ∈ Set.Ioo l u) ∧ ∀ W : Pattern α → ℝ,
      ∃ r ∈ Set.Ioo l u, ∃ b o τ T, 0 < τ ∧ 0 < T ∧ ∀ᶠ n in atTop,
        let margin := oriented b ((sample b o v r τ T).mean law (patternMean π Q W) n)
        margin ≤ 0 ∧ (Informative π Q W → margin < 0) := by
  obtain ⟨b,f,hm⟩ := eigenbasis hπ hrev
  obtain ⟨v,hv,hsep⟩ := exists_terminal hl hu (show Function.Injective (fun x : Set.range f => x.val) from Subtype.val_injective)
  refine ⟨v,hv,fun W => ?_⟩
  obtain ⟨r,hr,hd⟩ := (Set.Ioo_infinite hu).exists_notMem_finite
    (eventually_cofinite.mp (regular_cofinite f (grouped f (coefficients b W) (link π b))))
  have hpos : ∀ i, 0 < v i := fun i => hl.trans (hv i).1
  have hr' := hl.trans hr.1
  refine ⟨r,hr,adverse_of_detection hπ hn hQ hpos hr' W
    (block_detect hm (decay_nonneg hQ hm) ?_ hpos hr' hsep W (not_not.mp hd))⟩
  intro x hx i j he y z hyz
  have hpos' : 0 < transition Q x y z := lt_of_le_of_ne
    (Matrix.exp_smul_nonneg hQ.nonneg hx.le y z) (Ne.symm (right_ne_zero_of_mul hyz))
  by_contra hne
  have hj : Repeated.Mode Q (f i) (b j) := he.symm ▸ hm j
  exact hs ⟨f i,b i,b j,hm i,hj,y,z,(Repeated.reach_iff_pos hQ hx y z).mpr hpos',
    sub_ne_zero.mpr (by rwa [mul_comm (b j y)] at hne)⟩

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- For a fixed table, only a repeated mode visible within a single
class permits success on every profile in a positive open interval. Paper `ext:single`. -/
theorem classes_iff (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hrev : IsReversible π Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    VisibleRate Q ↔ ∃ W : Pattern α → ℝ, ∀ (v : Leaves → ℝ) (r : ℝ),
      (∀ i, v i ∈ Set.Ioo l u) → r ∈ Set.Ioo l u → Wins π Q v r W := by
  constructor
  · rintro ⟨a,f,g,hf,hg,hi⟩
    exact ⟨difference f g, fun _ _ hv hr => wins_of_modes hπ hn hQ hf hg hi
      (fun i => hl.trans (hv i).1) (hl.trans hr.1)⟩
  rintro ⟨W,hw⟩
  by_contra hs
  obtain ⟨v,hv,ha⟩ := class_adverse_means hπ hn hQ hrev hs hl hu
  obtain ⟨r,hr,b,o,τ,T,hτ,hT,hbad⟩ := ha W
  obtain ⟨n,he⟩ := hbad.exists
  have h := Sample.limsup_wins_le_half _ law hπ hn hQ W b n he.1
  have hle : (1:ℝ≥0∞) ≤ 1/2 := (hw v r hv hr b o τ T hτ hT n).limsup_eq.ge.trans h
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)] at hle
  norm_num at hle

end CasterGTR
