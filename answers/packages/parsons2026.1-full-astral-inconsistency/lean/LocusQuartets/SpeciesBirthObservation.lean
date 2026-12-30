module

public import LocusQuartets.SpeciesBirthWeights
public import LocusQuartets.SpeciesBirthSample
public import LocusQuartets.MenuProjection

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

open MeasureTheory
open LocusQuartets.Frame (cross flip)

variable {α Ω : Type*} [DecidableEq α] [Finite α] {B : Full α}
    [MeasurableSpace Ω] {K : Ω → ℕ}

/-- One family supplies a full locus and gene history, shared across the
quartets. The set S denotes silence of the ordinary clock. Only the
no-proposal event and the silent one-proposal event prescribe score laws. -/
structure Observation (p : Clock B) (agg : Bool) (μ : Measure Ω) (K : Ω → ℕ)
    (S : Set Ω) (G : ∀ ω, Tagged α (K ω)) : Prop where
  count : Measurable K
  proposal : ∀ k, μ.real {ω | K ω = k} = proposals p.load k
  votes : ∀ f, Measurable fun ω => (G ω).weight agg f
  silent : MeasurableSet S
  zero : ∀ f : Frame α, f.Shows B.topology → ∀ A : Set ℝ, MeasurableSet A →
    μ.real {ω | K ω = 0 ∧ ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∈ A} =
      proposals p.load 0 * B.ordinary f (A.indicator 1)
  one : ∀ f : Frame α, ∀ hf : f.Shows B.topology, ∀ A : Set ℝ, MeasurableSet A →
    μ.real {ω | K ω = 1 ∧ ω ∈ S ∧
        ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∈ A} =
      proposals p.load 1 *
        (Real.exp (-p.ordinary * B.tree.height) * p.quiet hf agg (A.indicator 1))

namespace Tagged

section
omit [Finite α]
variable {agg : Bool} {G : ∀ ω, Tagged α (K ω)}
    (hv : ∀ f, Measurable fun ω => (G ω).weight agg f)

private def column (k x : ℕ) : Fin ((k+1)^4+1) :=
  ⟨min x ((k+1)^4),Nat.lt_succ_of_le (min_le_right _ _)⟩

private def report (k : ℕ) (agg : Bool) (f : Frame α) (G : ∀ ω, Tagged α (K ω)) (ω : Ω) :
    Report k :=
  ⟨column k ((G ω).weight agg f),column k ((G ω).weight agg (cross f)),
    column k ((G ω).weight agg (cross (flip f)))⟩

omit [MeasurableSpace Ω] in
private theorem report_diff (f : Frame α) (agg : Bool) (G : ∀ ω, Tagged α (K ω))
    {k : ℕ} {ω : Ω} (hk : K ω = k) :
    (report k agg f G ω).diff =
      ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) := by
  subst k
  simp only [report,Report.diff,column,min_eq_left ((G ω).bound agg _)]

private def draw {k : ℕ} (d : Menu k) : LocusQuartets.Draw (Report k) where
  n := Fintype.card (Report k)
  value := (Fintype.equivFin _).symm
  mass i := d.mass ((Fintype.equivFin _).symm i)
  nonneg _ := d.nonneg _
  total := ((Fintype.equivFin _).symm.sum_comp d.mass).trans d.total

private theorem draw_test {k : ℕ} (d : Menu k) (F : ℝ → ℝ) :
    (draw d).run (fun r => F r.diff) = d.run F :=
  (Fintype.equivFin _).symm.sum_comp (fun r => d.mass r * F r.diff)

include hv

theorem measurable (A C : Set α) :
    Measurable fun ω => (G ω).weights agg A C := by
  unfold Tagged.weights
  by_cases he : ∃ f : Frame α, Tagged.sides f = {A,C}
  · simp only [dite_eq_left he]
    exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hv he.choose)
  · simp only [dite_eq_right he]
    exact measurable_const

private theorem report_measurable (k : ℕ) (f : Frame α) (r : Report k) :
    MeasurableSet {ω | report k agg f G ω = r} := by
  cases r
  simp only [report,Report.mk.injEq,← Fin.val_inj,column,Set.ofPred_and]
  have hm (g : Frame α) (i : ℕ) :
      MeasurableSet {ω | min ((G ω).weight agg g) ((k+1)^4) = i} :=
    measurableSet_eq_fun ((hv g).min measurable_const) measurable_const
  exact (hm _ _).inter ((hm _ _).inter (hm _ _))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Conditional law of the split counts from an observed genealogy,
including unobserved histories with arbitrary births and losses. -/
theorem residual (f : Frame α) (k : ℕ) (E : Set Ω) (he : MeasurableSet E)
    (hk : ∀ ω ∈ E, K ω = k) :
    ∃ d : LocusQuartets.Draw (Report k), ∀ A : Set ℝ,
      μ.real {ω | ω ∈ E ∧ ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f) ∈ A} =
        μ.real E * d.run (fun r => A.indicator (1 : ℝ → ℝ) r.diff) := by
  obtain ⟨d,hd⟩ := Menu.run_of_event μ E (report k agg f G)
    (fun r => he.inter (report_measurable hv k f r))
  refine ⟨draw d,fun A => ?_⟩
  rw [draw_test,← hd]
  congr 1
  ext ω
  exact and_congr_right fun hw => by rw [report_diff f agg G (hk ω hw)]

end
end Tagged

namespace Observation

variable {p : Clock B} {agg : Bool} {μ : Measure Ω} {S : Set Ω}
    {G : ∀ ω, Tagged α (K ω)} (h : Observation p agg μ K S G)

include h

theorem measurable (A C : Set α) :
    Measurable fun ω => (G ω).weights agg A C :=
  Tagged.measurable h.votes A C

variable [IsProbabilityMeasure μ]

private theorem nonsilent {f : Frame α} (hf : f.Shows B.topology) :
    μ.real ({ω | K ω = 1} \ S) =
      proposals p.load 1 * (1 - Real.exp (-p.ordinary * B.tree.height)) := by
  have he := h.one f hf Set.univ MeasurableSet.univ
  simp only [Set.mem_univ,and_true,Set.indicator_univ,
    (p.quiet_report hf agg).normalized,mul_one] at he
  have ht := measureReal_inter_add_sdiff (μ := μ) (s := {ω | K ω = 1}) h.silent
  rw [h.proposal] at ht
  change μ.real ({ω | K ω = 1} ∩ S) = _ at he
  linarith

/-- The menus on histories with further proposals or with a nonsilent
ordinary clock are obtained by conditioning the observed copy counts. -/
theorem sample : Sample p agg μ (fun ω => (G ω).weights agg) K := by
  refine ⟨h.count,h.measurable,fun f hf => ?_⟩
  have hm (k : ℕ) : MeasurableSet {ω | K ω = k} := h.count (measurableSet_singleton _)
  obtain ⟨d,hd⟩ := Tagged.residual h.votes μ f 1 ({ω | K ω = 1} \ S)
    ((hm 1).diff h.silent) (fun _ h => h.1)
  choose g hg using fun k => Tagged.residual h.votes μ f (k+2) {ω | K ω = k+2} (hm _) (fun _ h => h)
  refine ⟨⟨d,g⟩,fun k A hA => ?_⟩
  simp only [Tagged.frame]
  match k with
  | 0 => exact h.zero f hf A hA
  | 1 =>
    let X (ω : Ω) := ((G ω).weight agg f : ℝ) - (G ω).weight agg (cross f)
    have he : {ω | K ω = 1 ∧ X ω ∈ A} ∩ S = {ω | K ω = 1 ∧ ω ∈ S ∧ X ω ∈ A} := by
      ext; simp only [Set.mem_inter_iff,Set.mem_ofPred]; tauto
    have he' : {ω | K ω = 1 ∧ X ω ∈ A} \ S = {ω | ω ∈ {ω | K ω = 1} \ S ∧ X ω ∈ A} := by
      ext; simp only [Set.mem_sdiff,Set.mem_ofPred]; tauto
    rw [← measureReal_inter_add_sdiff h.silent,he,he',h.one f hf A hA,hd A,h.nonsilent hf]
    simp only [Clock.row,Clock.oneRow,guardClock]
    ring
  | k+2 =>
    refine (hg k A).trans ?_
    rw [h.proposal]
    rfl

end Observation

end LocusQuartets.Species
