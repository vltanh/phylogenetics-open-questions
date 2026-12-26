module

public import HybridCutoff.Order

@[expose] public noncomputable section

open HybridCutoff Finset MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace HybridCutoffProof

private lemma mean_tail {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
    (Y : Fin m → Ω → ℝ) (hy : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (B t z : ℝ) (hB : 0 < B) (ht : 0 ≤ t)
    (hr : ∀ i ω, Y i ω ∈ Set.Icc 0 B) (hz : ∀ i, (∫ ω, Y i ω ∂μ) = z) :
    μ.real {ω | t ≤ |z - (∑ i, Y i ω) / (m : ℝ)|} ≤
      2 * Real.exp (-2 * (m : ℝ) * (t / B)^2) := by
  have hind := hi.comp (γ := fun _ => ℝ) (fun _ x => x - z)
    (fun _ => measurable_id.sub_const _)
  have hmgf (i : Fin m) (_ : i ∈ univ) :
      HasSubgaussianMGF (fun ω => Y i ω - z) ((‖B-0‖₊/2)^2) μ := by
    have hh := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hy i).aemeasurable (.of_forall (hr i))
    rw [hz] at hh
    exact hh
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind (c := fun _ => (‖B-0‖₊/2)^2) hmgf
  have hp : 0 < (m : ℝ) := by positivity
  have hpos : 0 ≤ (m : ℝ) * t := mul_nonneg hp.le ht
  have he : -((m : ℝ) * t)^2 / (2 * ((∑ _ : Fin m, (‖B-0‖₊ / 2)^2 : ℝ≥0) : ℝ)) =
      -2 * (m : ℝ) * (t / B)^2 := by
    simp [Real.norm_eq_abs,abs_of_pos hB]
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

private lemma unit_mean {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc 0 1) : (∑ k, x k) / (n : ℝ) ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => (hx k).1) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ))]
  simpa using (sum_le_sum (s := univ) fun k _ => (hx k).2)

lemma corruption_mean {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) (bad : Finset (Fin n))
    (B : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hb : bad.card ≤ B)
    (hx : ∀ i, x i ∈ Set.Icc 0 1) (hy : ∀ i, y i ∈ Set.Icc 0 1)
    (hc : ∀ k ∉ bad, |x k - y k| ≤ δ) :
    |(∑ k, x k) / (n : ℝ) - (∑ k, y k) / (n : ℝ)| ≤ δ + B / (n : ℝ) := by
  have hpos : 0 < (n : ℝ) := by positivity
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k : Fin n, (δ + if k ∈ bad then 1 else 0) := by
      apply sum_le_sum
      intro k _
      split
      · exact abs_le.mpr (by constructor <;> linarith [(hx k).1,(hx k).2,(hy k).1,(hy k).2])
      simpa using hc k ‹_›
    _ = (n : ℝ)*δ + bad.card := by
      rw [sum_add_distrib,sum_boole]
      simp
    _ ≤ _ := by
      rw [add_mul,div_mul_cancel₀ _ hpos.ne',mul_comm δ]
      exact add_le_add le_rfl (by exact_mod_cast hb)

private lemma bounded_scan {n : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (Q : (J → Triple) → Prop) (R : J → Routes)
    (Y X : Fin n → Ω → J → Triple)
    (t δ η : ℝ) (B : ℕ) (ht : 0 < t) (hδ : 0 ≤ δ) (hη : t + δ + B / (n : ℝ) ≤ η)
    (hq : ∀ U : J → Triple, 0 ≤ η → (∀ j w i, U j w i ∈ Set.Icc 0 1) →
      (∀ j w i, (R j).moments w i ∈ Set.Icc 0 1) →
      (∀ j w i, |U j w i - (R j).moments w i| ≤ η) → Q U)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hmean : ∀ k j w i, (∫ ω, Y k ω j w i ∂μ) = (R j).moments w i)
    (hy : ∀ k ω j w i, Y k ω j w i ∈ Set.Icc 0 1)
    (hx : ∀ k ω j w i, X k ω j w i ∈ Set.Icc 0 1)
    (hbad : ∀ ω, ∃ bad : Finset (Fin n), bad.card ≤ B ∧
      ∀ k ∉ bad, ∀ j w i, |X k ω j w i - Y k ω j w i| ≤ δ) :
    μ.real {ω | ¬ Q (tripleMeans (fun k => X k ω))} ≤
      12 * (Fintype.card J : ℝ) * Real.exp (-2 * (n : ℝ) * t^2) := by
  let bad := fun z : J × Bool × Fin 3 =>
    {ω | t ≤ |(R z.1).moments z.2.1 z.2.2 - tripleMeans (fun k => Y k ω) z.1 z.2.1 z.2.2|}
  have hy' (k j w i) : Measurable (fun ω => Y k ω j w i) := by
    exact (measurable_pi_apply i).comp ((measurable_pi_apply w).comp
      ((measurable_pi_apply j).comp (hY k)))
  have hp (j w i) : (R j).moments w i ∈ Set.Icc 0 1 := by
    let k : Fin n := ⟨0,hn⟩
    rw [← hmean k j w i]
    refine ⟨integral_nonneg fun ω => (hy k ω j w i).1,?_⟩
    have hi := (integrable_const (μ := μ) (1 : ℝ)).mono'
      (hy' k j w i).aestronglyMeasurable (.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hy k ω j w i).1]
        exact (hy k ω j w i).2)
    simpa using integral_mono hi (integrable_const (μ := μ) (1 : ℝ)) (fun ω => (hy k ω j w i).2)
  have bound (z : J × Bool × Fin 3) : μ.real (bad z) ≤ 2 * Real.exp (-2 * (n : ℝ) * t^2) := by
    obtain ⟨j,w,i⟩ := z
    have hi := hind.comp (γ := fun _ => ℝ) (fun _ y => y j w i)
      (fun _ => (measurable_pi_apply i).comp ((measurable_pi_apply w).comp (measurable_pi_apply j)))
    simpa only [div_one,bad,tripleMeans] using mean_tail μ hn (fun k ω => Y k ω j w i)
      (fun k => hy' k j w i) hi 1 t ((R j).moments w i) one_pos ht.le
      (fun k ω => hy k ω j w i) (fun k => hmean k j w i)
  refine (measureReal_mono (s₂ := ⋃ z, bad z) ?_ (measure_ne_top μ _)).trans
    ((measureReal_iUnion_fintype_le bad).trans ((sum_le_sum (fun z _ => bound z)).trans_eq ?_))
  · intro ω hfail
    by_contra hnone
    obtain ⟨S,hS,hclean⟩ := hbad ω
    apply hfail
    refine hq _ (le_trans (by positivity) hη)
      (fun j w i => unit_mean hn (fun k => hx k ω j w i)) hp ?_
    intro j w i
    have hn' : ω ∉ bad (j,w,i) := fun he => hnone (Set.mem_iUnion.mpr ⟨(j,w,i),he⟩)
    have hh : |(R j).moments w i - tripleMeans (fun k => Y k ω) j w i| < t :=
      lt_of_not_ge hn'
    refine (abs_sub_le _ (tripleMeans (fun k => Y k ω) j w i) _).trans ?_
    have hc := corruption_mean hn (fun k => X k ω j w i) (fun k => Y k ω j w i) S B δ hδ hS
      (fun k => hx k ω j w i) (fun k => hy k ω j w i) (fun k hk => hclean k hk j w i)
    rw [abs_sub_comm] at hh
    unfold tripleMeans at hh ⊢
    linarith
  simp
  ring

/-- `thm:sample` Concentration for a specified family of tests. -/
lemma triplet_sample {d n : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (names : J → Fin 3 → Fin d) (h : Fin d) (R : J → Routes)
    (Y X : Fin n → Ω → J → Triple)
    (t δ η : ℝ) (B : ℕ) (ht : 0 < t) (hδ : 0 ≤ δ) (hη : t + δ + B / (n : ℝ) ≤ η)
    (hg : ∀ j, (R j).geometry (names j) h) (hm : ∀ j, (R j).margin η)
    (hw : ∃ j, (R j).witness η)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hmean : ∀ k j w i, (∫ ω, Y k ω j w i ∂μ) = (R j).moments w i)
    (hy : ∀ k ω j w i, Y k ω j w i ∈ Set.Icc 0 1)
    (hx : ∀ k ω j w i, X k ω j w i ∈ Set.Icc 0 1)
    (hbad : ∀ ω, ∃ bad : Finset (Fin n), bad.card ≤ B ∧
      ∀ k ∉ bad, ∀ j w i, |X k ω j w i - Y k ω j w i| ≤ δ) :
    μ.real {ω | reports names (tripleMeans (fun k => X k ω)) η ≠ {h}} ≤
      12 * (Fintype.card J : ℝ) * Real.exp (-2 * (n : ℝ) * t^2) := by
  exact bounded_scan μ hn (fun X' => reports names X' η = {h}) R Y X t δ η B ht hδ hη
    (fun U hn' => triplet_recovery names h R U η hn' hg hm hw) hY hind hmean hy hx hbad

/-- `thm:sample` Concentration for the complete triple scan. -/
lemma scan_sample {d n : ℕ} {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (names : J → Fin 3 → Fin d) (C : Cycle d) (hC : attachments C) (hc : coversDown C names) (R : J → Routes)
    (Y X : Fin n → Ω → J → Triple)
    (t δ η : ℝ) (B : ℕ) (ht : 0 < t) (hδ : 0 ≤ δ) (hη : t + δ + B / (n : ℝ) ≤ η)
    (hg : ∀ j, (R j).onCycle C (names j)) (hm : ∀ j, (R j).separation η)
    (htime : ∀ j, (R j).pathTimes C (names j))
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hmean : ∀ k j w i, (∫ ω, Y k ω j w i ∂μ) = (R j).moments w i)
    (hy : ∀ k ω j w i, Y k ω j w i ∈ Set.Icc 0 1)
    (hx : ∀ k ω j w i, X k ω j w i ∈ Set.Icc 0 1)
    (hbad : ∀ ω, ∃ bad : Finset (Fin n), bad.card ≤ B ∧
      ∀ k ∉ bad, ∀ j w i, |X k ω j w i - Y k ω j w i| ≤ δ) :
    μ.real {ω | ¬ (orient names (tripleMeans (fun k => X k ω)) η =
      ({C.hybrid}, {x | C.rootSide = some x}) ∧
      ∀ x y, orderScan names (tripleMeans (fun k => X k ω)) η x y ↔ precedes C x y)} ≤
      12 * (Fintype.card J : ℝ) * Real.exp (-2 * (n : ℝ) * t^2) := by
  refine bounded_scan μ hn (fun U => orient names U η = ({C.hybrid}, {x | C.rootSide = some x}) ∧
    ∀ x y, orderScan names U η x y ↔ precedes C x y) R Y X t δ η B ht hδ hη ?_
    hY hind hmean hy hx hbad
  intro U hn' hu hp he
  exact ⟨scan_recovery names C hC hc R U η hn' hg hm hu hp he,
    order_recovery names C hC hc R U η hn' hg hm htime hu hp he⟩

end HybridCutoffProof
