module

public import CircularValidation.Moment
public import CircularValidation.Sampling
public import CircularValidation.Joint

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

open MeasureTheory Real

variable {n s : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Ω → Distance n} {L ε α : ℝ}


lemma mean_dis (b : ∀ x, isDissimilarity (D x)) (μ : Measure Ω) :
    isDissimilarity (expected μ D) := by
  constructor
  · intro i j
    have u (w) := (b w).1 i j
    unfold expected; simp_rw [u]
  · intro i
    have u (w) := (b w).2 i
    simp [expected,u]

omit [MeasurableSpace Ω] in
lemma avg_dis (b : ∀ x, isDissimilarity (D x)) (v : Fin s → Ω) :
    isDissimilarity (average D v) := by
  constructor
  · intro i j
    have u (w) := (b w).1 i j
    unfold average; simp_rw [u]
  · intro i
    have u (w) := (b w).2 i
    simp [average,u]

lemma one_pair (μ : Measure Ω) [IsProbabilityMeasure μ] (r : 0 < L) (t : 0 < ε)
    (u : 0 < s) (p : Chord n) (m : Measurable (fun x => D x p.1 p.2))
    (h : ∀ x, D x p.1 p.2 ∈ Set.Icc (0:ℝ) L) :
    (copies μ s).real {v | ε < |average D v p.1 p.2 - expected μ D p.1 p.2|} ≤
      2 * exp (-((s:ℝ) * (2*(ε/L)^2))) := by
  let f (x) := D x p.1 p.2 / L
  have a : Measurable f := m.div_const _
  have b (x) : f x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (h x).1 r.le,(div_le_one r).mpr (h x).2⟩
  refine le_trans ?_ (additive_exp μ a b (s := s) (by positivity) (div_pos t r))
  refine measureReal_mono ?_
  intro v k
  change ε/L < |(∑ i, f (v i))/(s:ℝ) - (∫ x, f x ∂μ)|
  have e : (∑ i, f (v i))/(s:ℝ) = average D v p.1 p.2 / L := by
    simp only [f,← sum_div,average]
    ring
  rw [e]
  simp only [f,integral_div,← sub_div,abs_div,abs_of_pos r]
  exact (div_lt_div_iff_of_pos_right r).mpr k

/-- `thm:bounded` Independent bounded matrices yield simultaneous calibration with arbitrary dependence among pairs. -/
theorem Proof.iid_bound {n s : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → Distance n)
    (b : ∀ x, isDissimilarity (D x)) (m : ∀ i j, Measurable (fun x => D x i j))
    (L ε : ℝ) (r : 0 < L) (t : 0 < ε) (u : 0 < s)
    (h : ∀ x i j, D x i j ∈ Set.Icc (0:ℝ) L) :
    let ν := Measure.pi fun _ : Fin s => μ
    ν.real {v | ¬within ε (average D v) (expected μ D)} ≤ riskBound n s L ε ∧
    ν.real {v | ¬covered ε (expected μ D) (average D v)} ≤ riskBound n s L ε := by
  let ν := copies μ s
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (copies μ s))
  let E (p : Chord n) := {v : Fin s → Ω | ε < |average D v p.1 p.2 - expected μ D p.1 p.2|}
  have k : ν.real {v | ¬within ε (average D v) (expected μ D)} ≤ riskBound n s L ε := by
    apply le_trans (b := ν.real (⋃ p ∈ chords n, E p))
    · refine measureReal_mono ?_ (measure_ne_top ν _)
      intro v y
      by_contra i
      apply y
      intro a c
      have e (x z : Fin n) (g : x < z) : |average D v x z - expected μ D x z| ≤ ε :=
        le_of_not_gt fun q => i (Set.mem_iUnion.mpr
          ⟨(x,z),Set.mem_iUnion.mpr ⟨chord_iff.mpr g,q⟩⟩)
      rcases lt_trichotomy a c with f|rfl|f
      · exact e _ _ f
      · rw [(avg_dis b v).2,(mean_dis b μ).2,sub_self,abs_zero];exact t.le
      · rw [(avg_dis b v).1 a c,(mean_dis b μ).1 a c];exact e _ _ f
    · refine le_trans (measureReal_biUnion_finset_le _ _) ?_
      have j := sum_le_card_nsmul (chords n) (fun p => ν.real (E p))
        (2*exp (-((s:ℝ)*(2*(ε/L)^2)))) (fun p _ => one_pair μ r t u p (m _ _) (fun x => h x _ _))
      simpa [riskBound] using j
  refine ⟨k,le_trans ?_ k⟩
  refine measureReal_mono ?_
  exact fun x g f => g (Proof.joint_coverage _ _ _ (mean_dis b μ) (avg_dis b x) f)

lemma radius_formula (hn : 2 ≤ n) (hs : 0 < s) (b : 0 < L) (a : 0 < α) (u : α < 1) :
    0 < hoeffdingRadius n s L α ∧ riskBound n s L (hoeffdingRadius n s L α) = α := by
  have w : 0 < (chords n).card :=
    card_pos.mpr ⟨(⟨0,by omega⟩,⟨1,by omega⟩),chord_iff.mpr (Nat.lt_succ_self _)⟩
  have j : (1:ℝ) ≤ (chords n).card := by exact_mod_cast w
  have e : 1 < 2*(chords n).card/α := (lt_div_iff₀ a).mpr (by linarith)
  have c := log_pos e
  have h := (show 0 < (s:ℝ) by exact_mod_cast hs)
  have t := (show 0 < ((chords n).card:ℝ) by linarith)
  unfold hoeffdingRadius
  refine ⟨by positivity,?_⟩
  unfold riskBound
  rw [mul_div_cancel_left₀ _ b.ne',sq_sqrt (by positivity)]
  rw [show (s:ℝ)*(2*(log (2*(chords n).card/α)/(2*(s:ℝ)))) =
    log (2*(chords n).card/α) by field_simp]
  rw [exp_neg,exp_log (by positivity)]
  field_simp

/-- `thm:hoeffding` The Hoeffding radius delivers the requested familywise level. -/
theorem Proof.hoeffding_level {n s : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → Distance n)
    (b : ∀ x, isDissimilarity (D x)) (m : ∀ i j, Measurable (fun x => D x i j))
    (L α : ℝ) (r : 0 < L) (a : 0 < α) (u : α < 1) (hn : 2 ≤ n) (hs : 0 < s)
    (h : ∀ x i j, D x i j ∈ Set.Icc (0:ℝ) L) :
    let ν := Measure.pi fun _ : Fin s => μ
    ν.real {v | ¬covered (hoeffdingRadius n s L α) (expected μ D) (average D v)} ≤ α := by
  obtain ⟨t,e⟩ := radius_formula hn hs r a u
  exact (Proof.iid_bound μ D b m L _ r t hs h).2.trans_eq e

end
end CircularValidation
