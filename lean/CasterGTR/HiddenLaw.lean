module

public import CasterGTR.Bridges
public import CasterGTR.Fourth
public import CasterGTR.SlowLimit
public import CasterGTR.Overlap

/-! # Pattern laws with a hidden common speed -/

@[expose] public noncomputable section
open Finset Filter Topology MeasureTheory Phylogenetics
open CasterGTRStatement (atSpeed speedLaw locus locus_eq EqualLaws)

namespace CasterGTR.Speed

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {π : α → ℝ} {Q : Matrix α α ℝ} {v : Leaves → ℝ}
    {f : α → α → ℝ} {k : α → ℝ} {z : α}

theorem site_probability (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hv : ∀ i, 0 < v i) (e : Equiv.Perm Leaves)
    (n : ℕ) {g : ℝ} (hg : 0 < g) :
    IsProbabilityMeasure (atSpeed π Q v e n g) := by
  have hp : 0 < rate n g := div_pos hg (by positivity)
  have hu := CasterGTRStatement.locus_probability hπ hn hQ true 3
    (fun i => mul_pos hp (hv (e i))) hp (show 0 < (n : ℝ)+2 by positivity) zero_lt_one n
  constructor
  unfold atSpeed
  rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ, Set.preimage_univ]
  exact hu.measure_univ

theorem site_tensor (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hv : ∀ i, 0 < v i) (e : Equiv.Perm Leaves)
    (n : ℕ) {g : ℝ} (hg : 0 < g) (m : Modes α) :
    ∫ p, tensor f m p ∂atSpeed π Q v e n g =
      (experiment (v ∘ e) g n).mean History.law (patternMean π Q (tensor f (m ∘ e))) n := by
  have hp : 0 < rate n g := div_pos hg (by positivity)
  unfold atSpeed
  rw [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  simp_rw [tensor_perm]
  unfold rate at hp
  rw [locus_eq true 3 (fun i => mul_pos hp (hv (e i))) hp (show 0 < (n : ℝ)+2 by positivity)
    zero_lt_one, Sample.law_integral _ _ hπ hn hQ]
  rfl

/-- Paper `lem:star`. -/
theorem site_limit (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hr : IsReversible π Q) (hf : ∀ i, Repeated.Mode Q (k i) (f i))
    (hv : ∀ i, 0 < v i) (e : Equiv.Perm Leaves) {g : ℝ} (hg : 0 < g) (m : Modes α) :
    Tendsto (fun n => ∫ p, tensor f m p ∂atSpeed π Q v e n g) atTop
      (𝓝 (fourth π f m * Real.exp (-(g * slope v k m)))) := by
  simp_rw [site_tensor hπ hn hQ hv e _ hg]
  have h := tends_star hπ hn hQ hr (v := v ∘ e) (fun i => hv _) hg (tensor f (m ∘ e))
  rwa [star_moment hf, fourth_perm, slope_perm] at h

/-- Paper `lem:star`. -/
theorem site_zero (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hr : IsReversible π Q) (hf : ∀ i, Repeated.Mode Q (k i) (f i))
    (hz : ∀ u, f z u = 1) (hfull : Full π f z) (hv : ∀ i, 0 < v i)
    (e : Equiv.Perm Leaves) (n : ℕ) {g : ℝ} (hg : 0 < g) {m : Modes α}
    (h : fourth π f m = 0) :
    ∫ p, tensor f m p ∂atSpeed π Q v e n g = 0 := by
  rw [site_tensor hπ hn hQ hv e _ hg]
  simp [Sample.mean, absent_mean hr hf hz hfull ((fourth_perm π f m e).trans h)]

variable {d : ℕ} {G w : Fin d → ℝ}
theorem total (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hv : ∀ i, 0 < v i) (e : Equiv.Perm Leaves)
    (n : ℕ) (hG : ∀ j, 0 < G j) (hw : ∀ j, 0 < w j) (hs : ∑ j, w j = 1) :
    IsProbabilityMeasure (speedLaw π Q v e n G w) := by
  have hup (j) := (site_probability hπ hn hQ hv e n (hG j)).measure_univ
  constructor
  simp only [speedLaw, _root_.sum_apply,_root_.smul_apply,smul_eq_mul,hup,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hw i).le),hs,ENNReal.ofReal_one]

theorem combined (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hv : ∀ i, 0 < v i) (e : Equiv.Perm Leaves)
    (n : ℕ) (hG : ∀ j, 0 < G j) (hw : ∀ j, 0 < w j) (W : Pattern α → ℝ) :
    ∫ p, W p ∂speedLaw π Q v e n G w =
      ∑ j, w j * ∫ p, W p ∂atSpeed π Q v e n (G j) := by
  unfold speedLaw
  rw [integral_finsetSum_measure]
  · exact sum_congr rfl fun j _ => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw j).le, smul_eq_mul]
  · intro i _
    have := site_probability hπ hn hQ hv e n (hG i)
    exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

omit [DecidableEq α] in
/-- Paper `prop:common`. -/
theorem measure_ext {μ ν : Measure (Pattern α)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b : Module.Basis α ℝ (α → ℝ))
    (h : ∀ m, ∫ p, tensor b m p ∂μ = ∫ p, tensor b m p ∂ν) :
    μ = ν := by
  have hF (W : Pattern α → ℝ) : ∫ p, W p ∂μ = ∫ p, W p ∂ν := by
    have he : W = fun p => ∑ m, coefficients b W m * tensor b m p := funext (expand b W)
    rw [he,integral_finsetSum _ (fun _ _ => Integrable.of_finite),
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    exact sum_congr rfl fun m _ => by rw [integral_const_mul,integral_const_mul,h]
  refine Measure.ext_of_singleton fun x => ?_
  have ha := hF (({x} : Set (Pattern α)).indicator 1)
  rw [integral_indicator_one (measurableSet_singleton _),
    integral_indicator_one (measurableSet_singleton _)] at ha
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp ha

/-- All labelings of the same positive-duration species caterpillar
have a common pattern law. The speed probabilities may depend on
the labeling. Their support and mean are common. Paper `prop:common`. -/
theorem equal_laws (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hr : IsReversible π Q) {b : Module.Basis α ℝ (α → ℝ)}
    (hf : ∀ i, Repeated.Mode Q (k i) (b i)) (hs : Function.Injective k)
    (hz : ∀ u, b z u = 1) (hk : k z = 0) (hfull : Full π b z)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) : EqualLaws π Q ε := by
  classical
  obtain ⟨u,hu,hsep⟩ := exists_terminal (sub_pos.mpr he') (show 1-ε < 1+ε by linarith) hs
  have hu' (i) := (sub_pos.mpr he').trans (hu i).1
  let A := {m : Modes α // fourth π b m ≠ 0}
  have hz' : fourth π b (fun _ => z) = 1 := by simp [fourth,hz,hn]
  let a₀ : A := ⟨fun _ => z, ne_zero_of_eq_one hz'⟩
  let : Nonempty A := ⟨a₀⟩
  let c := fun i : A => fourth π b i.1
  let x := fun i : A => slope u k i.1
  let M := fun e n g (i : A) => ∫ p, tensor b i.1 p ∂atSpeed π Q u e n g
  have h0 : x a₀ = 0 := by simp [x,slope,a₀,hk]
  have hpos (i : A) : 0 ≤ x i :=
    sum_nonneg fun j _ => mul_nonneg (decay_nonneg hQ hf _) (hu' j).le
  have hx : Function.Injective x := fun _ _ h => Subtype.ext (hsep h)
  have hM e g (hp : 0 < g) (i : A) : Tendsto (fun n => M e n g i) atTop
      (𝓝 (c i * Real.exp (-(g * x i)))) := site_limit hπ hn hQ hr hf hu' e hp _
  have h1 e n g (hp : 0 < g) : M e n g a₀ = 1 := by
    have := site_probability hπ hn hQ hu' e n hp
    simp [M,a₀,tensor,hz]
  obtain ⟨d,G,hG,hst⟩ := overlap he he' (fun i : A => i.2) hpos hx hM a₀ hz' h0 h1
  have hG' j := (sub_pos.mpr he').trans (hG j).1
  refine ⟨u,d,G,hu,hG,?_⟩
  filter_upwards [hst] with n hn'
  obtain ⟨w,hw,hagree⟩ := hn'
  have hprob (e) := total hπ hn hQ hu' e n hG' (hw e).1 (hw e).2.1
  refine ⟨w,hw,hprob,fun e e' => ?_⟩
  suffices hl : speedLaw π Q u e n G (w e) = speedLaw π Q u e' n G (w e') from
    ⟨hl,by rw [hl]⟩
  have := hprob e
  have := hprob e'
  refine measure_ext b fun m => ?_
  rw [combined hπ hn hQ hu' e n hG' (hw e).1, combined hπ hn hQ hu' e' n hG' (hw e').1]
  by_cases hm : fourth π b m = 0
  · have ht (t : Equiv.Perm Leaves) (j : Fin d) :=
      site_zero hπ hn hQ hr hf hz hfull hu' t n (hG' j) hm
    simp [ht]
  exact hagree e e' ⟨m,hm⟩

omit [Fintype α] [DecidableEq α] [MeasurableSingletonClass α] in
/-- On equally distributed inputs the success probabilities of a split
estimator, summed over the generating splits, equal one. Paper `thm:main`. -/
theorem accuracy (μ : Fin 3 → Measure (Pattern α)) (hp : ∀ q, IsProbabilityMeasure (μ q))
    (he : ∀ q q', μ q = μ q') (T : (ℕ → Pattern α) → Fin 3) (ht : Measurable T) :
    ∑ q, (Measure.infinitePi (fun _ : ℕ => μ q)).real {p | T p = q} = 1 := by
  let ρ := Measure.infinitePi (fun _ : ℕ => μ 0)
  have : IsProbabilityMeasure (μ 0) := hp 0
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  calc
    _ = ∑ q : Fin 3, ρ.real (T ⁻¹' {q}) :=
      sum_congr rfl fun q _ => by rw [he q 0]; rfl
    _ = 1 := by
      have hd : Pairwise (fun i j : Fin 3 => Disjoint (T ⁻¹' {i}) (T ⁻¹' {j})) := by
        intro i j h
        exact Set.disjoint_left.mpr fun p hi hj => h ((show T p = i from hi).symm.trans hj)
      rw [← measureReal_iUnion_fintype hd (fun i => ht (measurableSet_singleton _))]
      rw [show (⋃ i, T ⁻¹' {i}) = Set.univ from by ext p; simp, probReal_univ]

end CasterGTR.Speed
