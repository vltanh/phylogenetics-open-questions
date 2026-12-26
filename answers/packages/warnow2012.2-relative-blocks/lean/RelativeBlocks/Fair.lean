module
public import RelativeBlocks.FairDefs
public import RelativeBlocks.IdealMoment

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma fair_families {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (h : fairSigns μ Y) : families μ Y 1 1 := by
  refine ⟨h.1, fun i => MemLp.of_bound (h.2 i).1 1 ?_,fun i => (h.2 i).2.2, ?_, ?_⟩
  · filter_upwards [(h.2 i).2.1] with w hw
    rw [Real.norm_eq_abs,hw]
  · intro i
    simpa using integral_congr_ae (μ := μ) (f := fun w => Y i w ^ 2) (g := fun _ => (1:ℝ))
      ((h.2 i).2.1.mono fun w hw => by dsimp only; rw [← sq_abs, hw,one_pow])
  · intro i
    apply le_of_eq
    simpa using integral_congr_ae (μ := μ) (f := fun w => Y i w ^ 4) (g := fun _ => (1:ℝ))
      ((h.2 i).2.1.mono fun w hw => by dsimp only; rw [← (show Even 4 by decide).pow_abs,hw,one_pow])

lemma sign_fourth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (h : fairSigns μ Y) (n : ℕ) :
    (∫ w, (∑ i ∈ range n, Y i w) ^ 4 ∂μ) = 3*(n:ℝ)^2-2*n := by
  have hf := fair_families h
  induction n with
  | zero => simp
  | succ n ih =>
    have h4 : (∫ w, Y n w ^ 4 ∂μ) = 1 := by
      simpa using integral_congr_ae (μ := μ) (f := fun w => Y n w ^ 4) (g := fun _ => (1:ℝ))
        ((h.2 n).2.1.mono fun w hw => by dsimp only; rw [← (show Even 4 by decide).pow_abs,hw,one_pow])
    have hs : MemLp (fun w => ∑ i ∈ range n, Y i w) 4 μ :=
      memLp_finsetSum _ (fun i _ => hf.2.1 i)
    have hi : IndepFun (fun w => ∑ i ∈ range n, Y i w) (Y n) μ := by
      rw [show (fun w => ∑ i ∈ range n, Y i w) = ∑ i ∈ range n, Y i by ext; simp]
      exact h.1.indepFun_finsetSum_of_notMem₀
          (fun i => (h.2 i).1.aemeasurable) (notMem_range_self (n := n))
    obtain ⟨hc,h2,_⟩ := family_moments hf (range n)
    have he := (sum_moments hs (hf.2.1 n) hi hc (h.2 n).2.2).2
    simp only [sum_range_succ]
    rw [he,ih,h4,h2,hf.2.2.2.1 n,card_range]
    push_cast
    ring

/-- `lem:path` Exact moments of a prefix of independent fair signs. -/
theorem sign_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (h : fairSigns μ Y) (n : ℕ) :
    MemLp (fun w => ∑ i ∈ range n, Y i w) 4 μ ∧
      (∫ w, (∑ i ∈ range n, Y i w) ∂μ) = 0 ∧
      (∫ w, (∑ i ∈ range n, Y i w) ^ 2 ∂μ) = n ∧
      (∫ w, (∑ i ∈ range n, Y i w) ^ 4 ∂μ) = 3*(n:ℝ)^2-2*n := by
  have hf := fair_families h
  obtain ⟨hc,h2,_⟩ := family_moments hf (range n)
  exact ⟨memLp_finsetSum _ (fun i _ => hf.2.1 i),hc,by simpa using h2,sign_fourth h n⟩

lemma family_atom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} (hp : signModel μ P Y)
    (hf : fairAtLength μ P Y) (n : ℕ) :
    let S := {w | P 1 w = n}
    let X := family P Y 0
    let N := increment P 0
    MemLp X 4 (μ.restrict S) ∧ (∫ w in S, X w ∂μ) = 0 ∧
      (∫ w in S, X w ^ 2 ∂μ) = (∫ w in S, N w ∂μ) ∧
      (∫ w in S, X w ^ 4 ∂μ) = ∫ w in S, 3*N w^2 - 2*N w ∂μ := by
  let S := {w | P 1 w = n}
  let X := family P Y 0
  let N := increment P 0
  have h1 : Measurable (P 1) := (measurable_pi_iff.mp (hp.2.1 1)) ⟨1,by decide⟩
  have hs : MeasurableSet S := (measurableSet_singleton n).preimage h1
  by_cases hS : μ S = 0
  · dsimp only
    rw [Measure.restrict_eq_zero.mpr hS]
    simp
  have := cond_isProbabilityMeasure hS
  have he : μ.restrict S = μ S • μ[|S] := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hS (measure_ne_top μ S), one_smul]
  have hv : (fun w => ∑ i ∈ range n, Y i w) =ᵐ[μ[|S]] X := by
    filter_upwards [ae_cond_mem hs] with w hw
    change P 1 w = n at hw
    simp [X,family,(hp.1 w).1,hw,Nat.Ico_zero_eq_range]
  have hn : (fun _ : Ω => (n:ℝ)) =ᵐ[μ[|S]] N := by
    filter_upwards [ae_cond_mem hs] with w hw
    change P 1 w = n at hw
    simp [N,increment,(hp.1 w).1,hw]
  obtain ⟨hm,h0,h2,h4⟩ := sign_moments (hf n hS) n
  dsimp only
  rw [he]
  refine ⟨(hm.ae_eq hv).smul_measure (measure_ne_top μ S),?_,?_,?_⟩
  · rw [integral_smul_measure,← integral_congr_ae hv,h0,smul_zero]
  · rw [integral_smul_measure,integral_smul_measure,
      ← integral_congr_ae (show (fun w => (∑ i ∈ range n, Y i w) ^ 2) =ᵐ[μ[|S]]
        (fun w => X w ^ 2) from hv.mono fun w hw => congrArg (fun x => x ^ 2) hw),
      ← integral_congr_ae hn,h2]
    simp
  · rw [integral_smul_measure,integral_smul_measure,
      ← integral_congr_ae (show (fun w => (∑ i ∈ range n, Y i w) ^ 4) =ᵐ[μ[|S]]
        (fun w => X w ^ 4) from hv.mono fun w hw => congrArg (fun x => x ^ 4) hw),
      ← integral_congr_ae (show (fun _ => 3*(n:ℝ)^2-2*n) =ᵐ[μ[|S]]
        (fun w => 3*N w^2-2*N w) from hn.mono fun w hw => congrArg (fun x => 3*x^2-2*x) hw),h4]
    simp

/-- `lem:path` Conditional fair signs give history orthogonality and fairness at the first length. -/
theorem fair_history {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hp : ∀ w, P 0 w = 0 ∧ Monotone (fun i => P i w))
    (hm : ∀ k, Measurable (history P k))
    (hf : ∀ k a, μ {w | history P k w = a} ≠ 0 →
      fairSigns μ[|{w | history P k w = a}] Y) :
    signModel μ P Y ∧ fairAtLength μ P Y := by
  refine ⟨⟨hp,hm,?_⟩,?_⟩
  · intro k a i j
    let S := {w | history P k w = a}
    by_cases hS : μ S = 0
    · rw [Measure.restrict_eq_zero.mpr hS]
      simp
    have := cond_isProbabilityMeasure hS
    have he : μ.restrict S = μ S • μ[|S] := by
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hS (measure_ne_top μ S),
        one_smul]
    have h := hf k a hS
    have hl (t) : MemLp (Y t) 2 μ[|S] := (fair_families h).2.1 t |>.mono_exponent (by norm_num)
    refine ⟨?_,?_⟩
    · rw [he]
      exact ((hl i).integrable_mul (hl j)).smul_measure (measure_ne_top μ S)
    split
    · rename_i hij
      subst j
      have hh := (fair_families h).2.2.2.1 i
      rw [he,integral_smul_measure]
      simp only [sq] at hh
      rw [hh]
      simp [measureReal_def]
    · rename_i hij
      have hh := (h.1.indepFun hij).integral_mul_eq_mul_integral (h.2 i).1 (h.2 j).1
      simp only [Pi.mul_apply,(h.2 i).2.2,zero_mul] at hh
      rw [he,integral_smul_measure,hh,smul_zero]
  · intro n
    let a : Fin (1+1) → ℕ := fun i => if i = 0 then 0 else n
    have he : {w | P 1 w = n} = {w | history P 1 w = a} := by
      ext w
      change P 1 w = n ↔ history P 1 w = a
      constructor
      · intro hw
        funext i
        fin_cases i <;> simp [history,a,hw,(hp w).1]
      · intro hw
        exact congrFun hw 1
    rw [he]
    exact hf 1 a

/-- `lem:path` Averaging the fair-sign moments over random family lengths. -/
theorem random_family_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} {a : ℝ}
    (hp : signModel μ P Y) (hx : lengthLaw μ P a) (hf : fairAtLength μ P Y) :
    MemLp (family P Y 0) 4 μ ∧ (∫ w, family P Y 0 w ∂μ) = 0 ∧
      (∫ w, family P Y 0 w ^ 2 ∂μ) = a ∧
      (∫ w, family P Y 0 w ^ 4 ∂μ) = ∫ w, 3*increment P 0 w^2 - 2*increment P 0 w ∂μ := by
  let S := fun n => {w | P 1 w = n}
  let X := family P Y 0
  let N := increment P 0
  let F := fun w => 3*N w^2 - 2*N w
  have h1 : Measurable (P 1) := (measurable_pi_iff.mp (hp.2.1 1)) ⟨1,by decide⟩
  have hs (n) : MeasurableSet (S n) := (measurableSet_singleton n).preimage h1
  have hu : ⋃ n, S n = Set.univ := by ext; simp [S]
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hne
    exact Set.disjoint_left.mpr (fun _ hi hj => hne (Eq.trans (Eq.symm hi) hj))
  have hN : Integrable N μ := hx.2.1.integrable (by norm_num)
  have hF : Integrable F μ :=
    (hx.2.1.integrable_sq.const_mul 3).sub (hN.const_mul 2)
  have he := family_atom hp hf
  have hn (n) : (∫ w in S n, X w ^ 4 ∂μ) = (∫ w in S n, F w ∂μ) := (he n).2.2.2
  have hs4 : Integrable (fun w => X w ^ 4) μ := by
    have hnorm (w) : ‖X w ^ 4‖ = X w ^ 4 := Real.norm_of_nonneg (by positivity)
    have h0 (n) : IntegrableOn (fun w => X w ^ 4) (S n) μ := by
      have h' : MemLp X ((4:ℕ):ENNReal) (μ.restrict (S n)) := (he n).1
      exact h'.integrable_norm_pow'.mono' (h'.aestronglyMeasurable.pow _)
        (ae_of_all _ fun _ => by rw [norm_pow])
    have hh := (hasSum_integral_iUnion hs hd hF.integrableOn).summable
    have h4 : Summable fun n => ∫ w in S n, ‖X w ^ 4‖ ∂μ := by
      simp_rw [hnorm,hn]
      exact hh
    simpa [hu] using integrableOn_iUnion_of_summable_integral_norm h0 h4
  have hl : MemLp X 4 μ := by
    have hmeas : AEStronglyMeasurable X μ := by
      simpa [hu] using AEStronglyMeasurable.iUnion (μ := μ) (s := S) (f := X)
        (fun i => (he i).1.aestronglyMeasurable)
    refine (integrable_norm_rpow_iff hmeas (by norm_num) (by simp)).mp ?_
    simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_eq_abs,
      (show Even 4 by decide).pow_abs] using hs4
  have heq {f : Ω → ℝ} (hi : Integrable f μ) :
      (∫ w, f w ∂μ) = ∑' n, ∫ w in S n, f w ∂μ := by
    simpa only [hu,Measure.restrict_univ] using integral_iUnion hs hd hi.integrableOn
  refine ⟨hl,?_,?_,?_⟩
  · have hz (n) : (∫ w in S n, X w ∂μ) = 0 := (he n).2.1
    exact (heq (hl.integrable (by norm_num))).trans (by simp [hz])
  · have h2 (n) : (∫ w in S n, X w ^ 2 ∂μ) = (∫ w in S n, N w ∂μ) := (he n).2.2.1
    exact (heq (integrable_pow4 hl 2 (by decide))).trans
      ((tsum_congr h2).trans ((heq hN).symm.trans hx.2.2))
  · exact (heq hs4).trans ((tsum_congr hn).trans (heq hF).symm)

/-- `lem:path` Independent family pairs with conditionally fair signs require only their cross moment. -/
theorem pair_law_of_fair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : ℕ → Ω → ℕ} {Y Z : ℕ → Ω → ℝ} {a d c : ℝ}
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (hf : fairAtLength μ P Y) (hg : fairAtLength μ Q Z)
    (hi : independentCopies μ (fun i w => (family P Y i w, family Q Z i w)))
    (hc : (∫ w, family P Y 0 w * family Q Z 0 w ∂μ) = c) :
    pairLaw μ (family P Y) (family Q Z) a d c := by
  obtain ⟨h1,h2,h3,_⟩ := random_family_moments hp hx hf
  obtain ⟨h4,h5,h6,_⟩ := random_family_moments hq hy hg
  exact ⟨hi,h1,h4,h2,h5,h3,h6,hc⟩

end RelativeBlocksProof
