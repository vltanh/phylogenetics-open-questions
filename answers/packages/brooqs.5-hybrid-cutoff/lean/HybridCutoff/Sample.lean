module

public import HybridCutoff.Decoder

@[expose] public noncomputable section

open HybridCutoff Finset MeasureTheory ProbabilityTheory
open scoped Classical

namespace HybridCutoffProof

variable {d : ℕ}

/-- `lem:route` The first support point in a finite positive mixture. -/
lemma route_cutoff {J : Type*} [Fintype J] (F : J → ℝ → ℝ) (weight age : J → ℝ)
    (j₀ : J) (hw : ∀ j, 0 < weight j) (hmin : ∀ j, age j₀ ≤ age j)
    (hbelow : ∀ j a, a < age j → F j a = 0)
    (habove : ∀ j a, age j < a → 0 < F j a)
    (hnonneg : ∀ j a, 0 ≤ F j a) :
    (∀ a < age j₀, ∑ j, weight j * F j a = 0) ∧
    (∀ a > age j₀, 0 < ∑ j, weight j * F j a) := by
  constructor
  · intro a ha
    exact sum_eq_zero fun j _ => by rw [hbelow _ _ (ha.trans_le (hmin j)),mul_zero]
  intro a ha
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (hnonneg i a))
    ⟨j₀,mem_univ _,mul_pos (hw _) (habove _ _ ha)⟩

/-- `thm:finite` A trimmed estimate with adversarial contamination. -/
lemma trimmed_bound {n : ℕ} (B : ℕ) (Y X : Fin n → ℝ)
    (corrupt : Finset (Fin n)) (v onset ε ζ : ℝ)
    (hB : corrupt.card ≤ B) (_hε : 0 ≤ ε) (_hζ : 0 ≤ ζ)
    (hY : ∀ i, onset ≤ Y i)
    (hX : ∀ i ∉ corrupt, |X i - Y i| ≤ ζ)
    (hmany : 2*B+1 ≤ (Finset.univ.filter (fun i => Y i ≤ onset+ε)).card)
    (hv : IsTrimmedValue B X v) :
    onset - ζ ≤ v ∧ v ≤ onset + ε + ζ := by
  constructor
  · by_contra! h
    have hs : univ.filter (fun i => X i ≤ v) ⊆ corrupt := by
      intro i hi
      by_contra hn
      linarith [(mem_filter.mp hi).2,(abs_le.mp (hX i hn)).1,hY i]
    exact (Nat.not_succ_le_self B) (hv.2.trans ((card_le_card hs).trans hB))
  by_contra! h
  let S := univ.filter (fun i => Y i ≤ onset + ε)
  have hs : S \ corrupt ⊆ univ.filter (fun i => X i < v) := by
    intro i hi
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_univ _,by linarith [(mem_filter.mp hm).2,(abs_le.mp (hX i hn)).2]⟩
  have hk := (le_card_sdiff corrupt S).trans ((card_le_card hs).trans hv.1)
  change 2*B+1 ≤ S.card at hmany
  omega

lemma endpoint_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {lo : ℝ} (h : LowerEndpoint μ X lo) : ∀ᵐ ω ∂μ, lo ≤ X ω := by
  have hs : ∀ᵐ ω ∂μ, ∀ n : ℕ, ¬ X ω ≤ lo - 1 / (n + 1 : ℝ) := by
    refine ae_all_iff.mpr fun n => ae_iff.mpr ?_
    simp only [not_not]
    exact h.1 _ (sub_lt_self _ (by positivity))
  filter_upwards [hs] with ω hω
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
  exact hω n (by linarith)

lemma count_lower {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (Y : Fin n → Ω → Z)
    (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y μ)
    (U : Set Z) (hU : MeasurableSet U) (p : ℝ) (h : ∀ i, μ.real (Y i ⁻¹' U) = p) (B : ℕ) :
    μ.real {ω | (univ.filter fun k => Y k ω ∈ U).card ≤ 2 * B} ≤ binomialTail n B p := by
  let pat := fun (S : Finset (Fin n)) i => if i ∈ S then U else Uᶜ
  let event := fun S => ⋂ i ∈ univ, Y i ⁻¹' pat S i
  have hpat (S : Finset (Fin n)) :
      μ.real (event S) = p ^ S.card * (1-p) ^ (n-S.card) := by
    have hm : ∀ i ∈ (univ : Finset (Fin n)), MeasurableSet (pat S i) := fun i _ =>
      by unfold pat; split; exact hU; exact hU.compl
    unfold event
    rw [measureReal_def,hi.measure_inter_preimage_eq_mul _ hm,ENNReal.toReal_prod]
    calc
      _ = ∏ i, if i ∈ S then p else 1-p := by
        apply prod_congr rfl
        intro i _
        change μ.real (Y i ⁻¹' pat S i) = _
        unfold pat
        split
        · exact h i
        rw [Set.preimage_compl,measureReal_compl (hU.preimage (hY i)),h]
        simp
      _ = _ := by
        rw [prod_ite,filter_mem_eq_inter,univ_inter,filter_notMem_eq_sdiff]
        simp [card_sdiff_of_subset (subset_univ S)]
  let strata := fun k => ⋃ S ∈ powersetCard k (univ : Finset (Fin n)), event S
  refine le_trans (measureReal_mono (s₂ := ⋃ k ∈ range (2*B+1), strata k) ?_ (measure_ne_top μ _))
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  · intro ω hω
    let S := univ.filter fun k => Y k ω ∈ U
    have hS : S.card ≤ 2 * B := hω
    refine Set.mem_iUnion₂.mpr ⟨S.card,mem_range.mpr (by omega),?_⟩
    refine Set.mem_iUnion₂.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,?_⟩
    apply Set.mem_iInter₂.mpr
    intro i _
    by_cases hm : Y i ω ∈ U <;> simp [pat,S,hm]
  unfold binomialTail
  apply sum_le_sum
  intro k _
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  calc
    _ = ∑ _S ∈ powersetCard k (univ : Finset (Fin n)), p ^ k * (1-p) ^ (n-k) := by
      refine sum_congr rfl fun S hS => ?_
      rw [hpat,(mem_powersetCard.mp hS).2]
    _ = _ := by simp [mul_assoc]

/-- `thm:finite` Simultaneous binomial failure bound. -/
lemma sample_bound {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (C : Cycle d) (hC : Valid C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y X : Fin n → Ω → Pair d → ℝ) (estimate : Ω → Pair d → ℝ)
    (B : ℕ) (_hn : 2*B < n) (r ε ζ Δ : ℝ) (hr : 0 < r) (hε : 0 < ε) (hζ : 0 ≤ ζ)
    (hsep : SeparatedValues (fun e => r*cutoff C e) Δ) (hgap : 2*(ε+2*ζ) < Δ)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hSupport : ∀ k e, LowerEndpoint μ (fun ω => Y k ω e) (r*cutoff C e))
    (p : Pair d → ℝ)
    (hp : ∀ k e, p e = (μ {ω | Y k ω e ≤ r*cutoff C e+ε}).toReal)
    (hX : ∀ ω, ∃ corrupt : Finset (Fin n), corrupt.card ≤ B ∧
      ∀ k ∉ corrupt, ∀ e, |X k ω e - Y k ω e| ≤ ζ)
    (hest : ∀ ω e, IsTrimmedValue B (fun k => X k ω e) (estimate ω e)) :
    (μ {ω | decode (cycleOrder C) (estimate ω) (ε+2*ζ) ≠ some (C.hybrid, C.rootSide)}).toReal
      ≤ ∑ e : Pair d, binomialTail n B (p e) := by
  let failure := fun e : Pair d =>
    {ω | (univ.filter fun k => Y k ω e ≤ r*cutoff C e+ε).card ≤ 2*B}
  have hlow : ∀ᵐ ω ∂μ, ∀ k e, r*cutoff C e ≤ Y k ω e :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun e => endpoint_ae (hSupport k e)
  refine (ENNReal.toReal_mono (measure_ne_top μ (⋃ e, failure e)) (measure_mono_ae ?_)).trans
    ((measureReal_iUnion_fintype_le failure).trans (sum_le_sum ?_))
  · filter_upwards [hlow] with ω hω
    intro hf
    by_contra hn
    obtain ⟨corrupt,hB,hclean⟩ := hX ω
    apply hf
    refine tolerant_decode C hC (estimate ω) r ε ζ Δ hr hε.le hζ hsep hgap ?_
    intro e
    have hne : ω ∉ failure e := fun hm => hn (Set.mem_iUnion.mpr ⟨e,hm⟩)
    exact trimmed_bound B (fun k => Y k ω e) _ corrupt _ _ _ _ hB hε.le hζ
      (fun k => hω k e) (fun k hk => hclean k hk e) (Nat.lt_of_not_ge hne) (hest ω e)
  intro e _
  exact count_lower μ Y hY hind {Z | Z e ≤ r*cutoff C e+ε}
    (measurableSet_le (measurable_pi_apply _) measurable_const) (p e)
    (fun k => (hp k e).symm) B

end HybridCutoffProof
