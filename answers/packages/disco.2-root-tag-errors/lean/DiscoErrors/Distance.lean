module
public import DiscoErrors.Raw

@[expose] public section
namespace DiscoErrors

open MeasureTheory ProbabilityTheory

private lemma internode_larger (u v s t c a R β : ℝ)
    (hv : 0 < v) (hvu : v ≤ u) (hR : 0 ≤ R)
    (ha : 0 ≤ a ∧ a ≤ R*c) (hu : u-c ≤ β)
    (hs : 0 ≤ s-a ∧ s-a ≤ R*(u-c)) (ht : 0 ≤ t-a ∧ t-a ≤ R*(v-c)) :
    |s/u - t/v| ≤ R*β/u := by
  have pos := hv.trans_le hvu
  have lo : 0 ≤ t/v := div_nonneg (by linarith [ht.1, ha.1]) hv.le
  have hi : t/v ≤ R := (div_le_iff₀ hv).mpr (by linarith [ht.2, ha.2])
  have bound := mul_le_mul_of_nonneg_left hu hR
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos]
  rw [show s-u*(t/v) = (s-a)-(t-a)-(u-v)*(t/v) by field_simp; ring]
  apply abs_le.mpr
  exact ⟨by linarith only [bound, hs.1, ht.2, mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hvu)],
    by linarith only [bound, hs.2, ht.1, mul_nonneg (sub_nonneg.mpr hvu) lo]⟩

/-- The common count C and sum A are shared off the error event.
The remaining count on either side is at most β. -/
theorem internodeSharp (K K' S S' C A R β : ℝ) (hR : 0 ≤ R) (margin : β < K)
    (ha : 0 ≤ A ∧ A ≤ R*C)
    (hk : 0 ≤ K-C ∧ K-C ≤ β) (hk' : 0 ≤ K'-C ∧ K'-C ≤ β)
    (hs : 0 ≤ S-A ∧ S-A ≤ R*(K-C)) (hs' : 0 ≤ S'-A ∧ S'-A ≤ R*(K'-C)) :
    K - β ≤ K' ∧ 0 < K' ∧ |S'/K' - S/K| ≤ R*β / max K K' := by
  have lo : K - β ≤ K' := by linarith [hk.2, hk'.1]
  have pos := (sub_pos.mpr margin).trans_le lo
  refine ⟨lo, pos, ?_⟩
  rcases le_total K K' with h | h
  · rw [max_eq_right h]
    exact internode_larger K' K S' S C A R β (by linarith [hk.1, hk.2]) h hR ha hk'.2 hs' hs
  · rw [max_eq_left h, abs_sub_comm]
    exact internode_larger K K' S S' C A R β pos h hR ha hk.2 hs hs'

private lemma internode_parts {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K S : Ω → ℝ) (R : ℝ) (ik : Integrable K μ) (is : Integrable S μ)
    (bounds : ∀ᵐ z ∂μ, 0 ≤ K z ∧ 0 ≤ S z ∧ S z ≤ R*K z) (U : Set Ω) :
    0 ≤ integralOn μ U K ∧ 0 ≤ integralOn μ U S ∧ integralOn μ U S ≤ R*integralOn μ U K := by
  unfold integralOn
  refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae (bounds.mono fun _ h => h.1)),
    integral_nonneg_of_ae (ae_restrict_of_ae (bounds.mono fun _ h => h.2.1)), ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_mono_ae is.integrableOn (ik.const_mul R).integrableOn
    (bounds.mono fun _ h => h.2.2)

/-- Stability for coverage-weighted mean distances when the clean numerator
and denominator agree and the competing error counts share an envelope. -/
theorem internodePopulation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (measE : MeasurableSet E) (K K' S S' B : Ω → ℝ)
    (R β : ℝ) (hR : 0 ≤ R)
    (ik : Integrable K μ) (ik' : Integrable K' μ)
    (is : Integrable S μ) (is' : Integrable S' μ) (ib : IntegrableOn B E μ)
    (oracle : ∀ᵐ z ∂μ, 0 ≤ K z ∧ 0 ≤ S z ∧ S z ≤ R*K z)
    (observed : ∀ᵐ z ∂μ, 0 ≤ K' z ∧ 0 ≤ S' z ∧ S' z ≤ R*K' z)
    (good : ∀ᵐ z ∂μ, z ∉ E → K z = K' z ∧ S z = S' z)
    (bad : ∀ᵐ z ∂μ, z ∈ E → K z ≤ B z ∧ K' z ≤ B z)
    (error : integralOn μ E B ≤ β) (margin : β < ∫ z, K z ∂μ) :
    let k := ∫ z, K z ∂μ
    let k' := ∫ z, K' z ∂μ
    let s := ∫ z, S z ∂μ
    let s' := ∫ z, S' z ∂μ
    k - β ≤ k' ∧ 0 < k' ∧ |s'/k' - s/k| ≤ R*β / max k k' := by
  have commonK : integralOn μ Eᶜ K = integralOn μ Eᶜ K' :=
    setIntegral_congr_ae measE.compl (good.mono fun _ h hz => (h hz).1)
  have commonS : integralOn μ Eᶜ S = integralOn μ Eᶜ S' :=
    setIntegral_congr_ae measE.compl (good.mono fun _ h hz => (h hz).2)
  have budget : integralOn μ E K ≤ β ∧ integralOn μ E K' ≤ β := by
    have he : ∀ᵐ z ∂μ.restrict E, K z ≤ B z ∧ K' z ≤ B z := by
      filter_upwards [ae_restrict_of_ae bad, ae_restrict_mem measE] with z h hz
      exact h hz
    exact ⟨(integral_mono_ae ik.integrableOn ib (he.mono fun _ h => h.1)).trans error,
      (integral_mono_ae ik'.integrableOn ib (he.mono fun _ h => h.2)).trans error⟩
  have split (f : Ω → ℝ) (hf : Integrable f μ) :
      (∫ z, f z ∂μ) - integralOn μ Eᶜ f = integralOn μ E f := by
    exact sub_eq_iff_eq_add.mpr (integral_add_compl measE hf).symm
  have h := internode_parts μ K S R ik is oracle E
  have h' := internode_parts μ K' S' R ik' is' observed E
  apply internodeSharp _ _ _ _ (integralOn μ Eᶜ K) (integralOn μ Eᶜ S) R β hR margin
  · exact (internode_parts μ K S R ik is oracle Eᶜ).2
  · rw [split K ik]
    exact ⟨h.1, budget.1⟩
  · rw [commonK, split K' ik']
    exact ⟨h'.1, budget.2⟩
  · rw [split K ik, split S is]
    exact h.2
  · rw [commonK, commonS, split K' ik', split S' is']
    exact h'.2

private lemma internode_direction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 0 < m) (Y X : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (fun z => (Y i z, X i z)))
    (indep : iIndepFun (fun i z => (Y i z, X i z)) μ)
    (R b κ ε d : ℝ) (hb : 0 < b) (hk : 0 < κ) (he : 0 < ε) (hd : 0 ≤ d ∧ d ≤ R)
    (bounded : ∀ i, ∀ᵐ z ∂μ, 0 ≤ Y i z ∧ Y i z ≤ b ∧ 0 ≤ X i z ∧ X i z ≤ R*Y i z)
    (counts : ∀ i, κ ≤ ∫ z, Y i z ∂μ)
    (means : ∀ i, (∫ z, X i z ∂μ) = d*(∫ z, Y i z ∂μ))
    (t : ℝ) (ht : |t| ≤ 1) :
    μ.real {z | (∑ i, (ε * Y i z + t * (X i z - d * Y i z))) ≤ 0} ≤
      Real.exp (-((m:ℝ)*(ε*κ)^2)/(2*((R+ε)*b)^2)) := by
  let F (p : ℝ × ℝ) := ε*p.1 + t*(p.2-d*p.1)
  have mf : Measurable F := (measurable_fst.const_mul ε).add
    ((measurable_snd.sub (measurable_fst.const_mul d)).const_mul t)
  have hR := hd.1.trans hd.2
  refine rawTail_ae μ m hm (fun i z => F (Y i z, X i z))
    (fun i => mf.comp (meas i))
    (indep.comp (γ := fun _ => ℝ) (fun _ => F) (fun _ => mf))
    ((R+ε)*b) (ε*κ) (by positivity) (by positivity) ?_ ?_
  · intro i
    filter_upwards [bounded i] with z hz
    obtain ⟨hy, hu, hx, hv⟩ := hz
    have hxy : |X i z - d*Y i z| ≤ R*Y i z := by
      rw [abs_le]
      constructor <;> linarith only [hx, hv, mul_nonneg hd.1 hy,
        mul_le_mul_of_nonneg_right hd.2 hy]
    calc
      _ ≤ |ε * Y i z| + |t * (X i z - d * Y i z)| := abs_add_le _ _
      _ ≤ ε * Y i z + R * Y i z := by
        rw [abs_of_nonneg (mul_nonneg he.le hy), abs_mul, ← one_mul (R * Y i z)]
        exact add_le_add le_rfl (mul_le_mul ht hxy (abs_nonneg _) zero_le_one)
      _ = (R+ε)*Y i z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  · intro i
    have iy : Integrable (Y i) μ := Integrable.of_bound (meas i).fst.aestronglyMeasurable b
      ((bounded i).mono fun _ h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2.1)
    have ix : Integrable (X i) μ := Integrable.of_bound (meas i).snd.aestronglyMeasurable (R*b)
      ((bounded i).mono fun _ h => by
        rw [Real.norm_eq_abs, abs_of_nonneg h.2.2.1]
        exact h.2.2.2.trans (mul_le_mul_of_nonneg_left h.2.1 hR))
    have ic : Integrable (fun z => X i z - d * Y i z) μ := ix.sub (iy.const_mul d)
    change ε*κ ≤ ∫ z, ε * Y i z + t * (X i z - d * Y i z) ∂μ
    rw [integral_add (iy.const_mul ε) (ic.const_mul t),
      integral_const_mul, integral_const_mul, integral_sub ix (iy.const_mul d),
      integral_const_mul, means i, sub_self, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (counts i) he.le

/-- Simultaneous control of a missing denominator and deviation from a target
distance d₀. The population distance d can have bias at most ρ. -/
theorem internodeConcentration {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 0 < m) (Y X : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (fun z => (Y i z, X i z)))
    (indep : iIndepFun (fun i z => (Y i z, X i z)) μ)
    (R b κ ε d d₀ ρ : ℝ) (hb : 0 < b) (hk : 0 < κ) (he : 0 < ε)
    (hd : 0 ≤ d ∧ d ≤ R) (bias : |d - d₀| ≤ ρ)
    (bounded : ∀ i, ∀ᵐ z ∂μ, 0 ≤ Y i z ∧ Y i z ≤ b ∧ 0 ≤ X i z ∧ X i z ≤ R*Y i z)
    (counts : ∀ i, κ ≤ ∫ z, Y i z ∂μ)
    (means : ∀ i, (∫ z, X i z ∂μ) = d*(∫ z, Y i z ∂μ)) :
    (μ {z | (∑ i, Y i z) ≤ 0 ∨ ρ + ε ≤ |(∑ i, X i z) / (∑ i, Y i z) - d₀|}).toReal ≤
      2 * Real.exp (-((m:ℝ)*(ε*κ)^2)/(2*((R+ε)*b)^2)) := by
  have h := internode_direction μ m hm Y X meas indep R b κ ε d hb hk he hd bounded counts means
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (h 1 (by norm_num)) (h (-1) (by norm_num))))
  intro z hz
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib, one_mul, neg_one_mul] at hz ⊢
  by_contra! hbad
  have pos : 0 < ∑ i, Y i z := by
    by_contra! hn
    linarith only [hbad.1, hbad.2, mul_nonpos_of_nonneg_of_nonpos he.le hn]
  have close : |(∑ i, X i z) / (∑ i, Y i z) - d| < ε := by
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_lt_iff₀ pos, abs_lt]
    constructor <;> linarith only [hbad.1, hbad.2]
  exact (not_lt.mpr (hz.resolve_left pos.not_ge)) ((abs_sub_le _ d _).trans_lt
    ((add_lt_add_of_lt_of_le close bias).trans_eq (add_comm ε ρ)))

end DiscoErrors
