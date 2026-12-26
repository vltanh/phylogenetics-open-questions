module

public import FiveCycleImages.Signs
public import FiveCycleImages.Order

@[expose] public noncomputable section

namespace FiveCycleImages


private lemma direct_pass (j : Row) (p : Params) (hp : rowDomain j p) :
    window j (render j false p) := by
  have := valid_signals j p hp
  cases j <;> simp only [window, admissible] at *
  · exact ⟨this.1, this.2.1⟩
  · exact this.1
  · exact ⟨this.1, this.2.2.1⟩
  · exact ⟨this.1, this.2.2.1⟩
  exact ⟨this.2, center_other p hp⟩

private lemma direct_only (j k : Row) (u : CF)
    (hu : admissible j (signals u)) (hw : window k u) : j = k := by
  cases j <;> cases k <;> simp only [window, admissible] at hu hw <;> grind

private lemma reverse_only (j k : Row) (u : CF) (hs : (signals (mirror u)).s = 0)
    (hu : admissible j (signals u)) (hw : window k (mirror u)) :
    j = .CD ∧ k = .CD := by
  have hm : mirror (mirror u) = u := orient_twice true u
  have hk : k = .CD := by cases k <;> simp only [window] at hw <;> grind
  subst k
  simp only [window, hm] at hw
  cases j <;> simp only [admissible] at hu <;> grind

/-- The true polynomial window holds. -/
theorem window_of_fits (j : Row) (rev : Bool) (u : CF) (hu : fits j rev u) :
    window j (orient rev u) := by
  obtain ⟨p, ⟨hp, rfl⟩, _⟩ := (full_image j rev u).2.mp hu
  unfold render
  rw [orient_twice]
  exact direct_pass j p hp

/-- A window excludes every other possible root in the same semidirected order. -/
theorem only_root (j k : Row) (f g : Bool) (u : CF)
    (hu : fits j f u) (hw : window k (orient g u)) :
    archive j f = archive k g := by
  obtain ⟨p, ⟨hp, rfl⟩, _⟩ := (full_image j f u).2.mp hu
  have hv := valid_signals j p hp
  by_cases he : f = g
  · subst g
    rw [show orient f (render j f p) = render j false p from orient_twice f _] at hw
    rw [direct_only j k _ hv hw]
  have hm : orient g (render j f p) = mirror (render j false p) := by
    cases f <;> cases g <;> first | rfl | contradiction
  rw [hm] at hw
  obtain ⟨rfl, rfl⟩ := reverse_only j k _ (no_reverse j p) hv hw
  rfl

private lemma mirror_cont : Continuous mirror := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [mirror] <;> fun_prop

private lemma open_direct (j : Row) : IsOpen {u : CF | window j u} := by
  have hs : Continuous fun u => (signals u).s := by
    simp only [signals]
    fun_prop
  have hf (i : Fin 9) : Continuous fun u => reduce0 u i := by
    fin_cases i <;> simp [reduce0] <;> fun_prop
  have hc : Continuous fun u => (signals u).center := by
    simp only [Signals.center, signals]
    fun_prop
  have hd : Continuous fun u => (signals u).delta := by
    simp only [Signals.delta, Signals.left, Signals.mid, Signals.mass, signals]
    fun_prop
  have he : Continuous fun u => (signals u).excess := by
    simp only [Signals.excess, Signals.left, Signals.mid, Signals.mass, signals]
    fun_prop
  cases j <;> simp only [window, Set.ofPred_and]
  · exact (isOpen_lt continuous_const hs).inter (isOpen_lt continuous_const he)
  · exact isOpen_lt hs continuous_const
  · exact (isOpen_lt continuous_const hs).inter (isOpen_lt hd continuous_const)
  · exact (isOpen_lt continuous_const hs).inter (isOpen_lt continuous_const hd)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const (hc.comp mirror_cont))

/-- Strict images avoid the entire closure of the union of wrong-root images. -/
theorem root_separated (j : Row) (rev : Bool) (u : CF) (hu : fits j rev u) :
    u ∉ closure {v | ∃ (k : Row) (g : Bool), archive k g ≠ archive j rev ∧ fits k g v} := by
  intro h
  have hc : Continuous (orient rev) := by
    cases rev
    · exact continuous_id
    exact mirror_cont
  obtain ⟨v, hw, k, g, hn, hv⟩ := mem_closure_iff.mp h _ ((open_direct j).preimage hc)
    (window_of_fits j rev u hu)
  exact hn (only_root k j g rev v hv hw)

private lemma openOrder : IsOpen {v : CF | strictOrder v} := by
  have hc (x : Fin 5) (i : Fin 3) : Continuous (fun v => quartet v x i) := by
    fin_cases x <;> fin_cases i <;> simp [quartet] <;> fun_prop
  unfold strictOrder
  simp only [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
  exact (isOpen_lt (hc i 1) (hc i 0)).inter (isOpen_lt (hc i 1) (hc i 2))

/-- The crossing and root inequalities give an open certificate even for an
observation off the image. Any nearby compatible labeling must agree. -/
theorem labeled_neighborhood (j : Row) (rev : Bool) (u : CF)
    (ho : strictOrder u) (hw : window j (orient rev u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : CF, dist v u < ε →
      ∀ (h : Fin 5) (b c d e : Fin 4) (k : Row) (g : Bool),
        compatible v h b c d e k g →
          h = 0 ∧ sameOrder b c d e ∧ archive k g = archive j rev := by
  have hc : Continuous (orient rev) := by
    cases rev
    · exact continuous_id
    exact mirror_cont
  have h := openOrder.inter ((open_direct j).preimage hc)
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp h u ⟨ho,hw⟩
  refine ⟨ε,hε,?_⟩
  rintro v hv a b c d e k g ⟨ht,hr,hf⟩
  obtain ⟨hs,hw'⟩ := hsub (Metric.mem_ball.mpr hv)
  have ha : a = 0 := by
    refine unique_hybrid (quartet v) 0 a ?_ ht
    intro i hi
    obtain ⟨h1,h2⟩ := hs i hi
    refine ⟨1,?_⟩
    intro l hl
    fin_cases l <;> first | exact h1 | exact h2 | contradiction
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hr ha
  have hd : sameOrder b c d e := order_unique b c d e h1 h2 h3 h4 h5
    _ _ _ _ _ _ (hs 4 (by decide)) (hs 1 (by decide)) h6 h7
  exact ⟨ha,hd,only_root k j g rev v (hf ha hd) hw'⟩

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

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

/-- Uniform error over every label and root certified by one box of frequencies. -/
theorem box_risk {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : 0 < m)
    (Y : Fin 15 → Fin m → Ω → ℝ) (hy : ∀ j i, Measurable (Y j i))
    (hi : ∀ j, iIndepFun (Y j) μ)
    (hr : ∀ j i ω, Y j i ω ∈ Set.Icc 0 1) (v : CF)
    (hz : ∀ j i, (∫ ω, Y j i ω ∂μ) = v j)
    (r : ℝ) (hr0 : 0 ≤ r) (wrong : Set Ω)
    (hsafe : ∀ ω, (∀ j, |v j - (∑ i, Y j i ω) / (m : ℝ)| ≤ r) → ω ∉ wrong) :
    μ.real wrong ≤ 30 * Real.exp (-2 * (m : ℝ) * r^2) := by
  let fail := fun j => {ω | r ≤ |v j - (∑ i, Y j i ω) / (m : ℝ)|}
  have hsub : wrong ⊆ ⋃ j, fail j := by
    intro ω hw
    by_contra hn
    refine hsafe ω (fun j => le_of_not_gt ?_) hw
    intro hj
    exact hn (Set.mem_iUnion.mpr ⟨j, hj.le⟩)
  have hb (j : Fin 15) : μ.real (fail j) ≤ 2 * Real.exp (-2 * (m : ℝ) * r^2) := by
    simpa [fail] using mean_tail μ hm (Y j) (hy j) (hi j) 1 r (v j)
      (by norm_num) hr0 (hr j) (hz j)
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le fail).trans ?_)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.trans (by norm_num; ring_nf; exact le_rfl)

end FiveCycleImages
