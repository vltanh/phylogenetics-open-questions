module

public import CorrelatedToB.Sample
public import CorrelatedToB.VectorLaw

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}

variable {I : Type*} [Fintype I] {w : I → ℝ} {θ : MetricData E}

theorem component_factors (N : RootedNetwork V E X) (θ : MetricData E) (m : Mode V) (s : QuartetTree X) :
    displayCF (component N θ m) (observe N) s = factors N m θ s := by
  cases m <;> simp [displayCF,Fintype.sum_sum_type,component,observe,factors,displaysCF,localCF]
  · apply add_eq_left.mpr
    exact sum_eq_zero fun g _ => by by_cases h : Displays (unroot g) s <;> simp [h]
  apply add_eq_right.mpr
  exact sum_eq_zero fun c _ => by by_cases h : Displays (N.displayedSides c) s <;> simp [h]

theorem component_dist [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hθ : N.IsMetric θ) (m : Mode V) :
    IsDist (component N θ m) := by
  cases m with
  | display =>
    constructor
    · rintro (c|g)
      · exact choiceWeight_nonneg hθ.isWeakMetric c
      exact le_rfl
    simp [Fintype.sum_sum_type,component,sum_choiceWeight hN hθ.isNormalized]
  | coalescent ρ =>
    constructor
    · rintro (c|g)
      · exact le_rfl
      exact (local_dist hN hb hθ (fun v => (ρ v).property)).1 g
    simp [Fintype.sum_sum_type,component,local_total hN hb hθ (fun v => (ρ v).property)]

/-- `lem:panel` The observed factors of a finite mixture are its component averages. -/
theorem panel_factors (N : RootedNetwork V E X) (θ : MetricData E)
    (w : I → ℝ) (f : I → Mode V) :
    displayCF (panel N w f θ) (observe N) = blend w (fun i => factors N (f i)) θ := by
  funext s
  unfold blend
  simp_rw [← component_factors]
  unfold displayCF panel
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : Displays (observe N z) s <;> simp [h]

/-- `lem:panel` The weighted observations give a probability law. -/
theorem panel_dist [Nonempty X] (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hθ : N.IsMetric θ)
    (hw : IsDist w) (f : I → Mode V) :
    IsDist (panel N w f θ) := by
  constructor
  · exact fun z => sum_nonneg fun i _ =>
      mul_nonneg (hw.1 _) ((component_dist hN hb hθ (f i)).1 z)
  unfold panel
  rw [sum_comm]
  simp_rw [← mul_sum, (component_dist hN hb hθ _).2, mul_one]
  exact hw.2

/-- `lem:panel` Positive mass observations resolve every quartet. -/
theorem panel_unique (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hX : 4 ≤ Fintype.card X)
    (hθ : N.IsMetric θ) (w : I → ℝ) (f : I → Mode V) :
    QuartetTests.DisplaysOne (panel N w f θ) (observe N) := by
  have hx : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  rintro (c|g) h
  · exact switch_quartet hN hb c
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  cases hf : f i with
  | display => simp [hf,component] at hi
  | coalescent ρ =>
    exact local_unique hN hb hθ (fun v => (ρ v).property) g
      (by simpa [hf,component] using (right_ne_zero_of_mul hi))

/-- `lem:panel` A finite panel satisfies the sufficient properties. -/
theorem panel_family (hN : N.IsPhylogenetic) (hb : N.IsBinary) (hw : IsDist w) (f : I → Mode V) :
    Family N (blend w (fun i => factors N (f i))) := by
  refine mixture_family _ _ hw.1 hw.2 ?_
  intro i
  cases f i with
  | display => exact displayed_family hN
  | coalescent ρ => exact vector_family hN hb (fun v => (ρ v).property)

/-- `lem:panel` True cut splits have positive probability. -/
theorem panel_supported (hN : N.IsPhylogenetic) (hθ : N.IsMetric θ)
    (hw : IsDist w) (f : I → Mode V) :
    Supported N (blend w (fun i => factors N (f i)) θ) := by
  intro s hs
  have hp (m : Mode V) : 0 < factors N m θ s := by
    cases m with
    | display =>
      obtain ⟨e,he⟩ := (inducedCutSplit_iff_exists_splitOffAt hN s).mp hs
      exact zero_lt_one.trans_eq (displayed_split hN θ hθ.isNormalized ∅ (by simp) e s he).1.symm
    | coalescent ρ => exact local_full hN hθ (fun v => (ρ v).property) _
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    exact absurd (hw.2.symm.le.trans (sum_nonpos (fun i _ => h i))) zero_lt_one.not_ge
  exact sum_pos' (fun j _ => mul_nonneg (hw.1 j) (hp (f j)).le)
    ⟨i,mem_univ i,mul_pos hi (hp (f i))⟩

/-- `thm:panel` Detectability implies consistency for the mixed observation law. -/
theorem panel_consistency (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hθ : N.IsMetric θ) (hw : IsDist w) (f : I → Mode V)
    (hdet : CFDetectable N (blend w (fun i => factors N (f i)) θ)) :
    Consistent N (panel N w f θ) (observe N) := by
  have hx : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  refine iid_consistency hN hX (panel_dist hN hb hθ hw f) (panel_unique hN hb hX hθ w f) ?_ ?_
  · rwa [panel_factors]
  rw [panel_factors]
  exact panel_supported hN hθ hw f

/-- `thm:panel` The finite mixture algorithm is consistent for generic parameters. -/
theorem panel_generic (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hw : IsDist w) (f : I → Mode V) :
    N.IsGenericNull {θ | N.IsMetric θ ∧ ¬ Consistent N (panel N w f θ) (observe N)} := by
  refine (generic_detection hN hb _ (panel_family hN hb hw f)).mono ?_
  exact fun _ h => ⟨h.1,fun hd => h.2 (panel_consistency hN hb hX h.1 hw f hd)⟩

open MeasureTheory

/-- `thm:panel` At every positive length vector the algorithm succeeds for almost all valid inheritance coordinates. -/
theorem panel_fixed (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hw : IsDist w) (f : I → Mode V)
    (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e) (d : V → E) :
    ∀ᵐ g : E → ℝ, N.IsMetric (coordMetric N d ℓ g) →
      Consistent N (panel N w f (coordMetric N d ℓ g)) (observe N) := by
  rw [ae_iff]
  refine measure_mono_null ?_ (fixed_detection hN hb _ (panel_family hN hb hw f) ℓ hℓ d)
  intro g hn
  by_contra h
  exact hn fun hθ => panel_consistency hN hb hX hθ hw f (by_contra fun hd => h ⟨hθ,hd⟩)

end CorrelatedToB
