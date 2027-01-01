module

public import CasterGTR.Defs
public import CasterGTR.Blocks
public import CasterGTR.Pair
public import CasterGTR.Fit

/-!
# The observable column laws of the binary resolution experiment

All rates and durations in the experiment are positive. The raw Kingman draw
gives a gene quartet with nonnegative pendants and a strictly positive internal
edge almost surely. Thus integrating directly over the raw draw gives the
observations of the statistical comparison.
-/

@[expose] public noncomputable section

namespace CasterGTRStatement

open Filter Finset MeasureTheory Topology Phylogenetics
variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  {π : α → ℝ} {Q : Matrix α α ℝ} {v : Leaves → ℝ} {r τ T : ℝ}

private theorem mean_eq (b : Bool) (o : Leaves) (hv : ∀ i, 0 < v i)
    (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ)
    (D : Fin 3 → (Leaves → ℝ) → ℝ → ℝ) :
    (∫ a, let g := draw b o v r τ T (width τ n) a
          D g.1 g.2.1 g.2.2 ∂law) =
      (CasterGTR.History.sample b o v r τ T).mean CasterGTR.History.law D n := by
  unfold CasterGTR.Sample.mean
  refine integral_congr_ae ?_
  filter_upwards [CasterGTR.History.sample_exact b o v r τ T hv hr hτ hT] with a ha
  exact congrArg (fun g : Raw => D g.1 g.2.1 g.2.2) (ha n).symm

theorem locus_eq (b : Bool) (o : Leaves) (hv : ∀ i, 0 < v i)
    (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ) :
    locus π Q b o v r τ T n =
      (CasterGTR.History.sample b o v r τ T).law CasterGTR.History.law π Q n := by
  unfold locus CasterGTR.Sample.law Caster.patternMeasure
  refine sum_congr rfl fun z _ => ?_
  refine congrArg (fun t : ℝ => ENNReal.ofReal t • Measure.dirac z) ?_
  exact mean_eq b o hv hr hτ hT n (mean π Q (fun y => if z = y then 1 else 0))

theorem locus_probability (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (b : Bool) (o : Leaves) (hv : ∀ i, 0 < v i)
    (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ) :
    IsProbabilityMeasure (locus π Q b o v r τ T n) := by
  rw [locus_eq b o hv hr hτ hT]
  exact CasterGTR.Sample.law_probability _ CasterGTR.History.law hπ hn hQ n

theorem data_eq (b : Bool) (o : Leaves) (hv : ∀ i, 0 < v i)
    (hr : 0 < r) (hτ : 0 < τ) (hT : 0 < T) (n : ℕ) :
    data π Q b o v r τ T n = CasterGTR.columns π Q b o v r τ T n := by
  unfold data CasterGTR.columns
  simp_rw [locus_eq b o hv hr hτ hT]

theorem wins_iff (hv : ∀ i, 0 < v i) (hr : 0 < r) (W : Pattern α → ℝ) :
    Wins π Q v r W ↔ CasterGTR.Wins π Q v r W := by
  constructor
  · intro h b o τ T hτ hT n
    have h' := h b o τ T hτ hT n
    rw [data_eq b o hv hr hτ hT n] at h'
    exact h'
  · intro h b o τ T hτ hT n
    rw [data_eq b o hv hr hτ hT n]
    exact h b o τ T hτ hT n

variable [MeasurableSingletonClass α]

theorem wins_of_modes (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    {k : ℝ} {f g : α → ℝ} (hf : Mode Q k f) (hg : Mode Q k g) (hi : Visible Q f g)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) : Wins π Q v r (difference f g) := by
  exact (wins_iff hv hr _).mpr (CasterGTR.wins_of_modes hπ hn hQ hf hg hi hv hr)

theorem singles_iff (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (hc : CasterGTR.Repeated.Connected Q) (hrev : IsReversible π Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    RepeatedRate Q ↔ ∀ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) →
      r ∈ Set.Ioo l u → ∃ W : Pattern α → ℝ, Wins π Q v r W := by
  refine (CasterGTR.singles_iff hπ hn hQ hc hrev hl hu).trans ?_
  exact forall_congr' fun v => forall_congr' fun r => forall_congr' fun hv =>
    forall_congr' fun hr => exists_congr fun W =>
      (wins_iff (fun i => hl.trans (hv i).1) (hl.trans hr.1) W).symm

theorem classes_iff (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    (∃ k f g, Mode Q k f ∧ Mode Q k g ∧ Visible Q f g) ↔ ∃ W : Pattern α → ℝ,
      ∀ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) → r ∈ Set.Ioo l u → Wins π Q v r W := by
  refine (CasterGTR.classes_iff hπ hn hQ hrev hl hu).trans ?_
  exact exists_congr fun W => forall_congr' fun v => forall_congr' fun r =>
    forall_congr' fun hv => forall_congr' fun hr =>
      (wins_iff (fun i => hl.trans (hv i).1) (hl.trans hr.1) W).symm

theorem simple_failure (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1) (hQ : IsRateMatrix Q)
    (hrev : IsReversible π Q) (hs : ¬ RepeatedRate Q)
    {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ (v : Leaves → ℝ) (r : ℝ), (∀ i, v i ∈ Set.Ioo l u) ∧ r ∈ Set.Ioo l u ∧
      ∀ W : Pattern α → ℝ, ∃ b o τ T, 0 < τ ∧ 0 < T ∧ ∀ᶠ n in atTop,
        let μ := data π Q b o v r τ T n
        limsup (fun k => μ {g | 0 < ∑ i ∈ range k, oriented b (W (g i))}) atTop ≤ 1 / 2 ∧
        ((∃ q s x, (∀ i, 0 ≤ s i) ∧ 0 < x ∧ mean π Q W q s x ≠ 0) →
          ∀ᵐ g ∂μ, ∀ᶠ k in atTop, ∑ i ∈ range k, oriented b (W (g i)) < 0) := by
  obtain ⟨v,r,hv,hr,h⟩ := CasterGTR.simple_failure hπ hn hQ hrev hs hl hu
  refine ⟨v,r,hv,hr,fun W => ?_⟩
  obtain ⟨b,o,τ,T,hτ,hT,hbad⟩ := h W
  refine ⟨b,o,τ,T,hτ,hT,?_⟩
  filter_upwards [hbad] with n h
  rw [data_eq b o (fun i => hl.trans (hv i).1) (hl.trans hr.1) hτ hT n]
  exact h

end CasterGTRStatement
