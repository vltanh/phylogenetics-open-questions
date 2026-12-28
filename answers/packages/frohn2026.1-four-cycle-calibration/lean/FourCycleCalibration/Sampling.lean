module

public import FourCycleCalibration.Errors
public import FourCycleCalibration.Margins

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FourCycleCalibration

lemma sign_tail {Ω : Type} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
    (Y : Fin m → Ω → ℝ) (hy : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (t z : ℝ) (ht : 0 ≤ t)
    (hr : ∀ i ω, Y i ω ∈ Set.Icc (-1) 1) (hz : ∀ i, (∫ ω, Y i ω ∂μ) = z) :
    μ.real {ω | t ≤ |z - (∑ i, Y i ω) / (m : ℝ)|} ≤
      2 * Real.exp (-2 * (m : ℝ) * (t / 2)^2) := by
  have hind := hi.comp (γ := fun _ => ℝ) (fun _ x => x - z)
    (fun _ => measurable_id.sub_const _)
  have hmgf (i : Fin m) (_ : i ∈ univ) :
      HasSubgaussianMGF (fun ω => Y i ω - z) ((‖(1:ℝ)-(-1)‖₊/2)^2) μ := by
    have hh := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hy i).aemeasurable (.of_forall (hr i))
    rw [hz] at hh
    exact hh
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind (c := fun _ => (‖(1:ℝ)-(-1)‖₊/2)^2) hmgf
  have hp : 0 < (m : ℝ) := by positivity
  have hpos : 0 ≤ (m : ℝ) * t := mul_nonneg hp.le ht
  have he : -((m : ℝ) * t)^2 / (2 * ((∑ _ : Fin m, (‖(1:ℝ)-(-1)‖₊ / 2)^2 : ℝ≥0) : ℝ)) =
      -2 * (m : ℝ) * (t / 2)^2 := by
    norm_num [Real.norm_eq_abs]
    field_simp
  rw [two_mul,← he]
  apply le_trans _ (add_le_add (h.measure_ge_le hpos) (h.neg.measure_ge_le hpos))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω hω
  have hu := mul_le_mul_of_nonneg_left (show t ≤ |z - (∑ i, Y i ω) / (m : ℝ)| from hω) hp.le
  rw [abs_sub_comm,← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne',
    show (m : ℝ) * z = ∑ _ : Fin m, z by simp,
    ← sum_sub_distrib] at hu
  exact le_abs.mp hu


lemma sign_abs (e : Entry) (x : Fin 4 → DNABase) : |quartetSign e x| = 1 := by
  have h (s y : DNABase) : |dnaSign s y| = 1 := by
    unfold dnaSign bitSign
    split <;> simp
  simp [quartetSign,abs_mul,h]

/-- `thm:global` -/
theorem all_moments_tail {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hk : 0 < k)
    (X : I → Fin k → Ω → (Fin 4 → DNABase)) (P : I → Entry → ℝ)
    (hm : ∀ i e n, Measurable (fun ω => quartetSign e (X i n ω)))
    (hi : ∀ i e, iIndepFun (fun n ω => quartetSign e (X i n ω)) μ)
    (hp : ∀ i e n, (∫ ω, quartetSign e (X i n ω) ∂μ) = P i e)
    (η : ℝ) (he : 0 < η) :
    μ.real {ω | ∃ i e, η ≤ |P i e - observed X ω i e|} ≤
      128 * (Fintype.card I : ℝ) * Real.exp (-2 * (k : ℝ) * (η / 2)^2) := by
  let bad (i : I) (e : Entry) := {ω | η ≤ |P i e - observed X ω i e|}
  let r := 2 * Real.exp (-2 * (k : ℝ) * (η / 2)^2)
  have hs (i e) : μ.real (bad i e) ≤ r :=
    sign_tail μ hk (fun n ω => quartetSign e (X i n ω)) (hm i e) (hi i e) η (P i e)
      he.le (fun n ω => abs_le.mp (sign_abs e (X i n ω)).le) (hp i e)
  have hu : {ω | ∃ i e, η ≤ |P i e - observed X ω i e|} = ⋃ i, ⋃ e, bad i e := by
    ext
    simp [bad]
  rw [hu]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : I, ∑ _ : Entry, r := by
      exact sum_le_sum fun i _ => (measureReal_iUnion_fintype_le _).trans
        (sum_le_sum fun e _ => hs i e)
    _ = _ := by simp [show Fintype.card Entry = 64 by decide,r]; ring


/-- `thm:global` -/
theorem global_sequence {Ω I J N : Type} [MeasurableSpace Ω] [Fintype I] {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hk : 0 < k)
    (X : I → Fin k → Ω → (Fin 4 → DNABase)) (P : I → Entry → ℝ)
    (hm : ∀ i e n, Measurable (fun ω => quartetSign e (X i n ω)))
    (hi : ∀ i e, iIndepFun (fun n ω => quartetSign e (X i n ω)) μ)
    (hp : ∀ i e n, (∫ ω, quartetSign e (X i n ω) ∂μ) = P i e)
    (R : Scan J) (p : I → Profile) (target : N) (reps : Set I) (hr : reps.Nonempty)
    (decodes : Set I → (I → Profile) → N → Prop)
    (sound : ∀ A label x, (∀ i ∈ A, label i = p i) → decodes A label x → x = target)
    (enough : ∀ A, reps ⊆ A → decodes A p target)
    (τ gap η δ : ℝ) (ht : 0 < τ) (hg : 0 < gap) (hg' : gap < 1)
    (he : 0 < η) (hs : 18*η ≤ τ*gap) (hd : 0 < δ)
    (hk' : 2 * Real.log (128 * (Fintype.card I : ℝ) / δ) ≤ (k : ℝ)*η^2)
    (hw : ∀ i ∈ reps, τ ≤ width (P i))
    (hshape : ∀ i, Shape R (P i) gap (p i)) :
    μ.real {ω | ¬ ((∃ v, FirstAt R η (observed X ω) decodes v target) ∧
      ∀ v x, FirstAt R η (observed X ω) decodes v x → x = target)} ≤ δ := by
  apply le_trans _ (le_trans (all_moments_tail μ hk X P hm hi hp η he) _)
  · refine measureReal_mono ?_
    intro ω hω
    by_contra hn
    exact hω (correct_prefix R P (observed X ω) p target reps hr decodes sound enough
      τ gap η ht hg hg' he hs hw (fun i => shape_margin R _ gap hg _ (hshape i))
      (fun i e => le_of_not_ge fun h => hn ⟨i,e,h⟩))
  · have h := Real.le_exp_log (128 * (Fintype.card I : ℝ) / δ)
    have hle := h.trans (Real.exp_le_exp.mpr
      (show Real.log (128 * (Fintype.card I : ℝ) / δ) ≤ 2 * (k : ℝ) * (η / 2)^2 by linarith))
    rw [show -2 * (k : ℝ) * (η / 2)^2 = -(2 * (k : ℝ) * (η / 2)^2) by ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm δ]
    exact (div_le_iff₀ hd).mp hle

/-- `thm:global` -/
theorem sufficient_sites (k : ℕ) (hk : 0 < k) (n τ gap δ : ℝ)
    (ht : 0 < τ) (hg : 0 < gap) (hl : 0 < Real.log (128*n/δ))
    (hk' : 648 * Real.log (128*n/δ) / (τ^2 * gap^2) ≤ k) :
    0 < Real.sqrt (2 * Real.log (128*n/δ) / k) ∧
    18 * Real.sqrt (2 * Real.log (128*n/δ) / k) ≤ τ*gap ∧
    2 * Real.log (128*n/δ) ≤ (k:ℝ) * (Real.sqrt (2 * Real.log (128*n/δ) / k))^2 := by
  have hp : 0 < (k:ℝ) := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ 2 * Real.log (128*n/δ) / (k:ℝ) by positivity)
  refine ⟨by positivity, ?_, by rw [hs, mul_div_cancel₀ _ hp.ne']⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, hs, ← mul_div_assoc, div_le_iff₀ hp]
  rw [div_le_iff₀ (by positivity)] at hk'
  linarith

/-- `thm:global` -/
theorem calibrated_sequence {Ω I J N : Type} [MeasurableSpace Ω] [Fintype I] {k : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hk : 0 < k)
    (X : I → Fin k → Ω → (Fin 4 → DNABase)) (P : I → Entry → ℝ)
    (hm : ∀ i e n, Measurable (fun ω => quartetSign e (X i n ω)))
    (hi : ∀ i e, iIndepFun (fun n ω => quartetSign e (X i n ω)) μ)
    (hp : ∀ i e n, (∫ ω, quartetSign e (X i n ω) ∂μ) = P i e)
    (R : Scan J) (p : I → Profile) (target : N) (reps : Set I) (hr : reps.Nonempty)
    (decodes : Set I → (I → Profile) → N → Prop)
    (sound : ∀ A label x, (∀ i ∈ A, label i = p i) → decodes A label x → x = target)
    (enough : ∀ A, reps ⊆ A → decodes A p target)
    (l u g₀ δ : ℝ) (L D : ℕ) (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1)
    (hg : 0 < g₀) (hg' : g₀ ≤ 1/2) (hd : 0 < δ) (hd' : δ < 1)
    (hw : ∀ i ∈ reps, l^D ≤ width (P i))
    (hshape : ∀ i, Shape R (P i) (g₀*(1-g₀)*l^(L-2)*(1-u)^2) (p i))
    (hsize : 648 * Real.log (128 * (Fintype.card I : ℝ) / δ) /
      ((l^D)^2 * (g₀*(1-g₀)*l^(L-2)*(1-u)^2)^2) ≤ k) :
    μ.real {ω | ¬ ((∃ v, FirstAt R (Real.sqrt (2 * Real.log (128 * (Fintype.card I : ℝ) / δ) / k))
        (observed X ω) decodes v target) ∧
      ∀ v x, FirstAt R (Real.sqrt (2 * Real.log (128 * (Fintype.card I : ℝ) / δ) / k))
        (observed X ω) decodes v x → x = target)} ≤ δ := by
  have hlt := sub_pos.mpr hu
  have h₀ : 0 < 1-g₀ := by linarith
  have hpos : 0 < g₀*(1-g₀)*l^(L-2)*(1-u)^2 := by positivity
  have hsmall : g₀*(1-g₀)*l^(L-2)*(1-u)^2 < 1 := by
    have h₁ : 1-g₀ ≤ 1 := by linarith
    have h₂ := pow_le_one₀ hl.le (hlu.trans hu.le) (n := L-2)
    have h₃ : (1-u)^2 ≤ 1 := pow_le_one₀ hlt.le (by linarith)
    calc
      _ ≤ g₀*1*1*1 := by gcongr
      _ < 1 := by linarith
  have hcard : 1 ≤ (Fintype.card I : ℝ) := by
    have h : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨hr.choose⟩
    exact_mod_cast h
  have hlog := Real.log_pos (show 1 < 128 * (Fintype.card I : ℝ) / δ by
    rw [lt_div_iff₀ hd]
    linarith)
  obtain ⟨he,hs,hk'⟩ := sufficient_sites k hk _ _ _ _ (pow_pos hl D) hpos hlog hsize
  exact global_sequence μ hk X P hm hi hp R p target reps hr decodes sound enough
    _ _ _ δ (pow_pos hl D) hpos hsmall he hs hd hk' hw hshape

end FourCycleCalibration
