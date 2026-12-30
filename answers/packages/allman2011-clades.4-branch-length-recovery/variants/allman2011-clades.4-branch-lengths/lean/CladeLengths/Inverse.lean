module

public import CladeLengths.Boundary

@[expose] public noncomputable section

namespace CladeLengths

open Phylogenetics Finset Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

lemma smooth_polynomial (H : Finset (Finset X)) (p : MvPolynomial (Finset X) ℚ) :
    ContDiff ℝ 1 (fun x => MvPolynomial.aeval (fill H x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p b hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    refine hp.mul ?_
    by_cases hb : b ∈ model_internal H univ
    · simp only [fill,dite_eq_left hb]
      exact contDiff_apply ℝ (fun _ : Edge H => ℝ) ⟨b,hb⟩
    simp only [fill,dite_eq_right hb]
    exact contDiff_const

theorem smooth_extension {H : Finset (Finset X)} (hh : IsHierarchy H) :
    ∃ F : (Edge H → ℝ) → Edge H → ℝ, ContDiff ℝ 1 F ∧
    ∀ len : Finset X → ℝ, (∀ B ∈ H, B ≠ univ → 0 < len B) →
      F (expo H len) = data H len := by
  let P := fun (G : Finset (Finset X)) => (model_section3_polynomial H G ∅).choose
  let F := fun (x : Edge H → ℝ) (e : Edge H) =>
    ∑ G : Finset (Finset X), if e.val ∈ G then MvPolynomial.aeval (fill H x) (P G) else 0
  refine ⟨F, contDiff_pi.mpr ?_, ?_⟩
  · intro i
    refine ContDiff.sum (s := univ) (fun G _ => ?_)
    by_cases hg : i.val ∈ G
    · simp only [ite_eq_left hg]
      exact smooth_polynomial H (P G)
    simp only [ite_eq_right hg]
    exact contDiff_const
  intro len hl
  let l := fun B => if B ∈ model_internal H univ then len B else 1
  have hp : ∀ B ∈ H, B ≠ univ → 0 < l B := by
    intro B hB hn
    dsimp [l]
    split
    · exact hl _ hB hn
    exact one_pos
  let σ : SpeciesTree X := ⟨H,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,l,hp⟩
  have hi : fill H (expo H len) = (fun b => Real.exp (-σ.length b)) := by
    funext b
    simp only [fill,expo,σ,l]
    split <;> rfl
  have heq (G : Finset (Finset X)) :
      MvPolynomial.aeval (fill H (expo H len)) (P G) = forestDist H len id univ G := by
    rw [hi, ← ((model_section3_polynomial H G ∅).choose_spec.choose_spec σ rfl).1]
    refine model_forestDist_congr_internal (len := l) hh ?_ hh.1 _
    intro A hm hc hn
    exact ite_eq_left (model_mem_internal.mpr ⟨hm,subset_univ _,hn,hc⟩)
  funext e
  simp only [F,data,cladeMass,heq]

theorem exact_axis {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : Continuous F) (hext : Extends H F)
    (i : Edge H) {t : ℝ} (ht : 0 < t) :
    F (Real.exp (-t) • Pi.single i 1) =
      (1 : Edge H → ℝ) - ((2:ℝ)/3 * Real.exp (-t)) • Pi.single i 1 := by
  obtain ⟨hmem, -, he, hcard⟩ := model_mem_internal.mp i.property
  have hlim : Tendsto (fun u => expo H (axisLength i.val t u)) atTop
      (𝓝 (Real.exp (-t) • Pi.single i 1)) := by
    refine tendsto_pi_nhds.mpr (fun j => ?_)
    by_cases hji : j = i
    · subst j
      simp [expo, axisLength]
    have hne : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    simp only [expo,axisLength,ite_eq_right hne,Pi.smul_apply,Pi.single_apply,
      ite_eq_right hji,smul_eq_mul,mul_zero]
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hh : Tendsto (fun u => data H (axisLength i.val t u)) atTop
      (𝓝 (F (Real.exp (-t) • Pi.single i 1))) := by
    refine (hF.continuousAt.tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    apply hext
    intro B _ _
    unfold axisLength
    split <;> assumption
  funext j
  have hz := clade_limit hb.1 he t (axisLength i.val t)
    (fun u => by simp [axisLength]) (fun B _ hne _ => by
      simp only [axisLength,ite_eq_right hne]; exact tendsto_id) j.val
  have eq := tendsto_nhds_unique (tendsto_pi_nhds.mp hh j) hz
  rw [eq, boundary_clade hb hmem he hcard ht (model_mem_internal.mp j.property).1]
  by_cases h : j = i
  · subst j
    simp
  have hne : j.val ≠ i.val := fun hh => h (Subtype.ext hh)
  simp [hne, h]

theorem exact_origin {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : Continuous F) (hext : Extends H F) :
    F 0 = 1 := by
  funext i
  have hz : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim := hz.smul (tendsto_const_nhds (x := (Pi.single i (1 : ℝ))))
  rw [zero_smul] at hlim
  have point := tendsto_pi_nhds.mp (hF.continuousAt.tendsto.comp hlim) i
  have right := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub
    ((tendsto_const_nhds (x := (2:ℝ)/3)).mul hz)
  rw [mul_zero,sub_zero] at right
  refine tendsto_nhds_unique point (right.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [exact_axis hb hF hext i ht]

theorem strict_derivative {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : ContDiff ℝ 1 F) (hext : Extends H F) :
    HasStrictFDerivAt F ((-(2:ℝ)/3) • ContinuousLinearMap.id ℝ (Edge H → ℝ)) 0 := by
  let L := fderiv ℝ F 0
  have hl : HasFDerivAt F L 0 := (hF.differentiable one_ne_zero 0).hasFDerivAt
  have h0 := exact_origin hb hF.continuous hext
  have basis (i : Edge H) : L (Pi.single i 1) = (-(2:ℝ)/3) • Pi.single i 1 := by
    let a : Edge H → ℝ := Pi.single i (1:ℝ)
    have hline : HasDerivAt (fun z : ℝ => z • a) a 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const a
    have hf : HasFDerivAt F L ((fun z : ℝ => z • a) 0) := by simpa using hl
    have hg := hf.comp_hasDerivAt (0:ℝ) hline
    have hr : HasDerivAt (fun z : ℝ => (1 : Edge H → ℝ) - (2/3 * z : ℝ) • a)
        ((-(2:ℝ)/3) • a) 0 := by
      simpa only [mul_one,zero_sub, neg_div, neg_smul] using
        (hasDerivAt_const (0:ℝ) (1 : Edge H → ℝ)).fun_sub
          (((hasDerivAt_id' (0:ℝ)).const_mul (2/3)).smul_const a)
    apply UniqueDiffWithinAt.eq_deriv (Set.Ioi (0:ℝ)) (uniqueDiffWithinAt_Ioi 0)
      hg.hasDerivWithinAt
    apply hr.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with z hz hz'
      have hp := neg_pos.mpr (Real.log_neg (show 0 < z from hz) (show z < 1 from hz'))
      have h := exact_axis hb hF.continuous hext i hp
      rw [neg_neg,Real.exp_log hz] at h
      exact h
    · simp [h0]
  have eq : L = (-(2:ℝ)/3) • ContinuousLinearMap.id ℝ (Edge H → ℝ) := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : ∑ i : Edge H, x i • Pi.single i (1:ℝ) = x := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      L x = L (∑ i : Edge H, x i • Pi.single i (1:ℝ)) := by rw [hx]
      _ = (-(2:ℝ)/3) • ∑ i : Edge H, x i • Pi.single i (1:ℝ) := by
        rw [map_sum, Finset.smul_sum]
        exact sum_congr rfl fun i _ => by rw [map_smul,basis,smul_comm]
      _ = _ := by rw [hx]; rfl
  rw [← eq]
  exact hF.contDiffAt.hasStrictFDerivAt hl one_ne_zero

theorem local_bounds {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {F : (Edge H → ℝ) → Edge H → ℝ} (hF : ContDiff ℝ 1 F) (hext : Extends H F) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : Edge H → ℝ, ‖x‖ < r → ‖y‖ < r →
      ‖x - y‖ ≤ 3 * ‖F x - F y‖ ∧ ‖F x - F y‖ ≤ ‖x - y‖ := by
  have ev := (strict_derivative hb hF hext).isLittleO.def (show 0 < (1:ℝ)/3 by norm_num)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨r, hr, ?_⟩
  intro x y hx hy
  have hp : (x,y) ∈ Metric.ball ((0,0) : (Edge H → ℝ) × (Edge H → ℝ)) r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa using hx) (by simpa using hy)
  let d := ((-2:ℝ)/3) • (x-y)
  have ha : ‖F x - F y - d‖ ≤ 1 / 3 * ‖x - y‖ := hball hp
  have hd : ‖d‖ = 2 / 3 * ‖x - y‖ := by
    unfold d
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
  have h1 := norm_sub_norm_le (F x - F y) d
  have h2 := norm_sub_norm_le d (F x - F y)
  rw [norm_sub_rev d] at h2
  constructor <;> linarith only [ha,hd,h1,h2]

theorem global_lower {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    (len : Finset X → ℝ) (hl : ∀ B ∈ H, B ≠ univ → 0 < len B) :
    ‖expo H len‖ ≤ (3/2 : ℝ) * ‖data H len - 1‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  obtain ⟨hm, -, hn, h2⟩ := model_mem_internal.mp i.property
  have hu := clade_upper hb hm hn h2 len hl
  have hd := norm_le_pi_norm (data H len - 1) i
  rw [Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs] at hd
  rw [Real.norm_eq_abs, expo, abs_of_pos (Real.exp_pos _)]
  change Real.exp (-len i.val) ≤ _
  change |cladeMass H len i.val - 1| ≤ _ at hd
  linarith only [hu, hd, neg_le_abs (cladeMass H len i.val - 1)]

/-- Uniform inverse stability against every positive same-topology competitor. -/
theorem long_edge_bound {H : Finset (Finset X)} (hb : IsBinaryHierarchy H) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ∀ l m : Finset X → ℝ,
    (∀ B ∈ H, B ≠ univ → 0 < l B) → (∀ B ∈ H, B ≠ univ → 0 < m B) →
    (‖expo H l‖ < ε ∨ ‖data H l - 1‖ < ε) →
      ‖data H l - 1‖ < 1 / 3 ∧ ‖expo H l - expo H m‖ ≤ 3 * ‖data H l - data H m‖ := by
  obtain ⟨F, hf, he⟩ := smooth_extension hb.1
  obtain ⟨r, hr, hpair⟩ := local_bounds hb hf he
  refine ⟨min (r/6) (1/3), by positivity, min_le_right _ _, ?_⟩
  intro l m hl hm hsmall
  have hs : ‖expo H l‖ < r/4 := by
    rcases hsmall with ht|ht
    · obtain ⟨ht,-⟩ := lt_min_iff.mp ht
      linarith
    obtain ⟨ht,-⟩ := lt_min_iff.mp ht
    have hu := global_lower hb l hl
    linarith
  have hlocal := (hpair (expo H l) 0 (by linarith [hs]) (by rwa [norm_zero])).2
  rw [he l hl, exact_origin hb hf.continuous he, sub_zero] at hlocal
  constructor
  · rcases hsmall with ht|ht
    · exact hlocal.trans_lt (lt_min_iff.mp ht).2
    exact (lt_min_iff.mp ht).2
  by_cases h : ‖expo H m‖ < r
  · have hu := (hpair (expo H l) (expo H m) (by linarith [hs]) h).1
    rwa [he l hl, he m hm] at hu
  have hu := global_lower hb m hm
  have hd := norm_sub_norm_le (data H m - 1) (data H l - 1)
  rw [sub_sub_sub_cancel_right, norm_sub_rev (data H m) (data H l)] at hd
  linarith only [h, hs, hu, hd, hlocal, norm_sub_le (expo H l) (expo H m)]

lemma binary_maximal {H G : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    (hg : IsHierarchy G) (h : H ⊆ G) : G = H := by
  refine Subset.antisymm ?_ h
  intro D hD
  suffices ∀ C ∈ H, D ⊆ C → D ∈ H from this _ hb.1.1 (subset_univ D)
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
  intro hC hdc
  by_cases h2 : 2 ≤ #C
  · obtain ⟨A,ha,B,hb',hd,hu⟩ := hb.2 _ hC h2
    have hx := hb.1.childClusters_eq_pair ha hb' hd hu
    rcases counts_subset_union_cases hg (h ha) (h hb') hd hD (hu.symm ▸ hdc) with he|he|he
    · rwa [he,hu]
    · exact ih A (mem_childClusters.mp (show A ∈ childClusters H C by simp [hx])).2.1 ha he
    · exact ih B (mem_childClusters.mp (show B ∈ childClusters H C by simp [hx])).2.1 hb' he
  have hd := card_pos.mpr (hg.2.2.1 _ hD)
  rwa [eq_of_subset_of_card_le hdc (by omega)]

lemma above_third (σ : SpeciesTree X) {C : Finset X} (hC : C.Nonempty)
    (h : 1 / 3 < cladeMass σ.clusters σ.length C) : C ∈ σ.clusters := by
  apply σ.mem_clusters_of_triples hC
  intro a ha b hb c hc
  have hac : a ≠ c := fun e => hc (e ▸ ha)
  have hbc : b ≠ c := fun e => hc (e ▸ hb)
  by_cases hab : a = b
  · subst b
    exact ⟨{a}, σ.singleton_mem a, mem_singleton_self _, mem_singleton_self _,
      fun he => hac (mem_singleton.mp he).symm⟩
  apply (Allman2011.triple_resolved_iff σ hab hac hbc).2
  refine lt_of_lt_of_le h ?_
  unfold SpeciesTree.rootedTripleProb SpeciesTree.rootedDist cladeMass
  refine sum_le_sum (fun G _ => ?_)
  by_cases hm : C ∈ G
  · have hw : ∃ D ∈ G, a ∈ D ∧ b ∈ D ∧ c ∉ D := ⟨C,hm,ha,hb,hc⟩
    rw [ite_eq_left hm, ite_eq_left hw]
  rw [ite_eq_right hm]
  split
  · exact forestDist_nonneg_of_ne_univ σ.isHierarchy
      (fun D hD hn => (σ.length_pos D hD hn).le) id σ.univ_mem G
  exact le_rfl

lemma topology_of_close {H : Finset (Finset X)} (hb : IsBinaryHierarchy H)
    {q : Edge H → ℝ} (hq : ‖q - 1‖ < 1 / 3)
    (τ : SpeciesTree X) (hτ : ‖q - compareData H τ‖ < 1 / 3) : τ.clusters = H := by
  apply binary_maximal hb τ.isHierarchy
  intro C hc
  by_cases hu : C = univ
  · exact hu.symm ▸ τ.univ_mem
  by_cases hcard : 2 ≤ #C
  · let i : Edge H := ⟨C,model_mem_internal.mpr ⟨hc,subset_univ _,hu,hcard⟩⟩
    have h1 := lt_of_le_of_lt (norm_le_pi_norm (q-1) i) hq
    have h2 := lt_of_le_of_lt (norm_le_pi_norm (q-compareData H τ) i) hτ
    rw [Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs, abs_lt] at h1
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h2
    apply above_third τ (hb.1.2.2.1 _ hc)
    change 1 / 3 < compareData H τ i
    linarith only [h1.1,h2.2]
  obtain ⟨a,ha⟩ := hb.1.2.2.1 _ hc
  have heq : {a} = C := eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
    (by rw [card_singleton]; omega)
  exact heq ▸ τ.singleton_mem a

/-- The observed coordinates are the true internal clades. The competing species tree
may have a different topology or unresolved vertices. -/
theorem recovery {H : Finset (Finset X)} (hb : IsBinaryHierarchy H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ τ : SpeciesTree X, σ.clusters = H →
      (‖expo H σ.length‖ < ε ∨ ‖compareData H σ - 1‖ < ε) →
      ‖compareData H σ - compareData H τ‖ < 1 / 3 →
      τ.clusters = H ∧
      ‖expo H σ.length - expo H τ.length‖ ≤ 3 * ‖compareData H σ - compareData H τ‖ ∧
      (compareData H σ = compareData H τ → σ.SameRootedMetricTree τ) := by
  obtain ⟨ε,hε,-,hlocal⟩ := long_edge_bound hb
  refine ⟨ε,hε,?_⟩
  intro σ τ hσ hsmall hclose
  have hpos : ∀ B ∈ H, B ≠ univ → 0 < σ.length B := by rw [← hσ]; exact σ.length_pos
  have hdata : compareData H σ = data H σ.length := by
    funext i
    dsimp [compareData, data]
    rw [hσ]
  rw [hdata] at hsmall
  have hnear := (hlocal _ _ hpos hpos hsmall).1
  rw [← hdata] at hnear
  have ht := topology_of_close hb hnear τ hclose
  have hpos' : ∀ B ∈ H, B ≠ univ → 0 < τ.length B := by rw [← ht]; exact τ.length_pos
  have hdata' : compareData H τ = data H τ.length := by
    funext i
    dsimp [compareData, data]
    rw [ht]
  have hdist := (hlocal _ _ hpos hpos' hsmall).2
  rw [← hdata,← hdata'] at hdist
  refine ⟨ht,hdist,?_⟩
  intro heq
  rw [heq,sub_self,norm_zero,mul_zero] at hdist
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp hdist)
  refine ⟨hσ.trans ht.symm, ?_⟩
  intro A hm hc hn
  rw [hσ] at hm
  have hv := congrFun he (⟨A,model_mem_internal.mpr ⟨hm,subset_univ _,hn,hc⟩⟩ : Edge H)
  exact neg_injective (Real.exp_injective hv)

end CladeLengths
