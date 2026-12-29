module

public import CorrelatedToB.GapDefs
public import CorrelatedToB.Switching

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Allman2023 Finset Filter Topology
open scoped Classical

variable {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
  {N : RootedNetwork V E X}


/-- `lem:gain` A displayed quartet has equal alternatives and a quantitative positive excess on its tree. -/
theorem tree_excess (hN : N.IsPhylogenetic) (c : N.ParentChoice) (θ : MetricData E)
    (l : ℝ) (hl : 0 < l) (hℓ : ∀ e, l ≤ θ.length e)
    (s : QuartetTree X) (hs : Displays (N.displayedSides c) s) :
    Excess (nmscCF N (N.choiceMetric θ c) 0) s (1 - Real.exp (-l)) := by
  obtain ⟨P,hP,e,he,hb,hn⟩ := exists_isKeptArc_of_displays hN hs
  obtain ⟨a,ha⟩ : P.Nonempty := card_pos.mp (by rw [s.card_of_mem hP]; decide)
  let M := N.choiceNetwork hN c a
  let f : {i // N.IsKeptArc c i} := ⟨e,he⟩
  have hM := isPhylogenetic_choiceNetwork hN c a
  have htree : ∀ f g, M.graph.target f = M.graph.target g → f = g :=
    fun _ _ h => eq_of_target_choiceNetwork hN c a h
  have ht := isMetric_choiceNetworkMetric (θ := θ) hN c a (fun i _ => hl.trans_le (hℓ i))
  have hp (x) (hx : x ∈ P) : M.IsBelow f x :=
    reaches_choiceNetwork hN c a _ _ (hb x hx)
  have hq (x) (hx : x ∈ s.taxa) (hxp : x ∉ P) : ¬M.IsBelow f x :=
    fun h => hn x hx hxp (reachesOff_of_reaches_choiceNetwork hN c a h)
  have hc : InducedCutSplit M s := by
    refine ⟨P,hP,(hasCutSplitOn_iff_separates hM _ _).mpr ⟨f,Or.inl ?_⟩⟩
    exact ⟨⟨a,s.subset_taxa hP ha,ha⟩,fun x hx =>
      not_avoidingReach_of_tree hM htree (hp x hx.2),fun x hx => hq x hx.1 hx.2⟩
  have h0 : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 := ⟨le_rfl,zero_le_one⟩
  unfold Excess
  simp_rw [← nmscCF_choiceNetwork hN c a h0.1]
  refine ⟨?_,cut_alternatives hM ht h0 s hc⟩
  intro r hr
  have hle := one_sub_exp_le_sub_nmscCF_of_tree hM ht h0 htree s hP (e := f) hp hq hr
  have hu : nmscCF M (N.choiceNetworkMetric θ c) 0 s ≤ 1 := by
    refine (single_le_sum (f := nmscCF M (N.choiceNetworkMetric θ c) 0)
      (fun t _ => nmscCF_nonneg_weak hM ht.isWeakMetric h0 t)
      (mem_treesOn.mpr (show s.taxa = s.taxa from rfl))).trans ?_
    exact (sum_nmscCF_weak hM ht.isNormalized h0.1 s.card_taxa).le
  have h1 := sub_le_self (nmscCF M (N.choiceNetworkMetric θ c) 0 s)
    (nmscCF_nonneg_weak hM ht.isWeakMetric h0 r)
  exact ⟨(sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (hℓ e))) 1).trans hle,h1.trans hu⟩

/-- `lem:gain` A forced switched quartet has the same lower bound in every mode. -/
theorem switch_excess (hN : N.IsPhylogenetic) (c : N.ParentChoice)
    (θ : MetricData E) (l : ℝ) (hl : 0 < l) (hℓ : ∀ e, l ≤ θ.length e)
    (s : QuartetTree X) {D : Set E} (hc : D ⊆ N.deletedArcs c)
    {e : E} (hs : N.SplitOffAt D e s) (m : Mode V) :
    Excess (factors N m (N.choiceMetric θ c)) s (1 - Real.exp (-l)) := by
  cases m with
  | display =>
    obtain ⟨h1,h0⟩ := displayed_split hN _ (isNormalized_choiceMetric hN θ c) D
      (fun _ hf => choiceMetric_inheritance_of_mem θ (hc hf)) _ _ hs
    change Excess (displaysCF N (N.choiceMetric θ c)) _ _
    refine ⟨fun t ht => ?_,fun t ht u hu => (h0 t ht).trans (h0 u hu).symm⟩
    rw [h1,h0 t ht,sub_zero]
    exact ⟨sub_le_self _ (Real.exp_pos _).le,le_rfl⟩
  | coalescent ρ =>
    simp only [factors]
    rw [local_corner _ _ (fun v => (ρ v).property)]
    exact tree_excess hN c θ l hl hℓ s (InPassing.displays_displayedSides_of_splitOffAt hN c hc hs)

omit [Fintype V] [Fintype E] in
/-- `lem:balance` Balancing the lower bounds gives a positive ordered gap. -/
theorem balanced_gap (g : ℝ) (hg : 0 < g)
    (p q f : QuartetTree X → ℝ) (s t u : QuartetTree X)
    (ht : t ∈ s.alternatives) (hu : u ∈ t.alternatives) (hu' : u ∈ s.alternatives)
    (hp : Excess p s g) (hq : Excess q t g)
    (hf : ∀ r ∈ treesOn s.taxa, f r = balance g * p r + (1 - balance g) * q r) :
    OrderedGap f s t u (margin g) := by
  have hs := QuartetTree.mem_alternatives.mp ht
  have ha := QuartetTree.mem_alternatives.mpr ⟨hs.1.symm,hs.2.symm⟩
  have hd : 0 < 1 + 2 * g := by positivity
  have ht0 : 0 < balance g := div_pos hg hd
  have ht1 : 0 < 1 - balance g := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  have h1 : margin g = balance g * g := by unfold margin balance; ring
  have h2 : margin g = (1 - balance g) * g - balance g := by
    unfold margin balance
    field_simp
    ring
  unfold OrderedGap
  rw [hf s (mem_treesOn.mpr rfl),hf t (mem_treesOn.mpr hs.1),
    hf u (mem_treesOn.mpr (QuartetTree.mem_alternatives.mp hu').1)]
  constructor
  · rw [hq.2 s ha u hu]
    linarith [mul_le_mul_of_nonneg_left (hp.1 u hu').1 ht0.le]
  linarith [mul_le_mul_of_nonneg_left (hp.1 t ht).2 ht0.le,
    mul_le_mul_of_nonneg_left (hq.1 s ha).1 ht1.le]

omit [Fintype V] [Fintype E] [Fintype X] [DecidableEq X] in
/-- `lem:balance` The lower bounds permit no larger ordered guarantee. -/
theorem best_margin (g x d : ℝ) (hg : 0 < g)
    (h1 : d ≤ x * g) (h2 : d ≤ (1 - x) * g - x) :
    d ≤ margin g := by
  apply (le_div_iff₀ (by positivity : 0 < 1 + 2 * g)).mpr
  linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + g),
    mul_le_mul_of_nonneg_left h2 hg.le]

/-- `thm:uniform` One common boundary parameter separates the three entries under every mode at any given positive lengths. -/
theorem uniform_witness (hN : N.IsPhylogenetic) (hb : N.IsBinary)
    (q : Finset X) (hq : q.card = 4) (hn : ¬IsTreelike N q)
    (l : ℝ) (hl : 0 < l) (ℓ : E → ℝ) (hℓ : ∀ e, l ≤ ℓ e) :
    ∃ θ s t u, N.IsWeakMetric θ ∧ θ.length = ℓ ∧ s ∈ treesOn q ∧ t ∈ treesOn q ∧
      u ∈ treesOn q ∧ s ≠ t ∧ u ≠ s ∧ u ≠ t ∧
      ∀ m : Mode V, OrderedGap (factors N m θ) s t u (margin (1 - Real.exp (-l))) := by
  obtain ⟨D,k,j,a,s,t,e,f,hD,hk,ht,hkD,hjD,hp,_,_,ho,hsq,htq,hst,hs,ht'⟩ :=
    exists_reduction hN hb hq hn
  obtain ⟨c,hc⟩ := InPassing.exists_parentChoice hD
  obtain ⟨u,hu,hu'⟩ := exists_mem_ne (by rw [s.card_alternatives]; decide :
    1 < s.alternatives.card) t
  obtain ⟨hue,hun⟩ := QuartetTree.mem_alternatives.mp hu
  have hs' := mem_treesOn.mp hsq
  have he := (mem_treesOn.mp htq).trans hs'.symm
  let g := 1 - Real.exp (-l)
  have hg : 0 < g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  let η : MetricData E := ⟨ℓ,0⟩
  let θ := N.choiceMetric η c
  have hz (i) (hi : N.graph.target i = N.graph.target k) (hin : i ≠ k) (hij : i ≠ j) :
      θ.inheritance i = 0 := choiceMetric_inheritance_of_mem η
        (hc (by_contra fun hh => (hp i hi hh).elim hin hij))
  have hw := isWeakMetric_choiceMetric (θ := η) hN (fun e => (hl.trans_le (hℓ e)).le) c
  have hτ : 0 ≤ balance g ∧ balance g ≤ 1 :=
    ⟨div_nonneg hg.le (by positivity),(div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨θ.withPair k j (balance g),s,t,u,isWeakMetric_withPair hw hk ht.symm hz hτ,
    rfl,hsq,htq,mem_treesOn.mpr (hue.trans hs'),hst,hun,hu',?_⟩
  intro m
  refine balanced_gap g hg (factors N m (θ.withPair k j 1)) (factors N m (θ.withPair k j 0)) _
    s t u (QuartetTree.mem_alternatives.mpr ⟨he,hst.symm⟩)
    (QuartetTree.mem_alternatives.mpr ⟨hue.trans he.symm,hu'⟩) hu ?_ ?_ ?_
  · obtain ⟨c',hc',he'⟩ := replace_parent hN c hc hk ht.symm hkD hp η
    change Excess (factors N m ((N.choiceMetric η c).withPair k j 1)) _ _
    rw [he']
    exact switch_excess hN c' η l hl hℓ s hc' hs m
  · have hp' (i) (hi : N.graph.target i = N.graph.target j) (hiD : i ∉ D) :=
      (hp i (hi.trans ht.symm) hiD).symm
    obtain ⟨c',hc',he'⟩ := replace_parent hN c hc hk.symm ht hjD hp' η
    change Excess (factors N m ((N.choiceMetric η c).withPair k j 0)) _ _
    rw [withPair_zero_eq _ hk,he']
    exact switch_excess hN c' η l hl hℓ t hc' ht' m
  intro r hr
  refine switch_affine hN c hc hk ht.symm hp r a ?_ η m _
  rw [mem_treesOn.mp hr,hs']
  exact ho

omit [Fintype V] [Fintype E] [Fintype X] in
/-- `thm:uniform` Convex averaging preserves an ordered gap. -/
theorem mean_gap {I : Type*} [Fintype I] (w : I → ℝ) (p : I → CF E X)
    (hw : IsDist w) (θ : MetricData E) (s t u : QuartetTree X) (d : ℝ)
    (h : ∀ i, OrderedGap (p i θ) s t u d) :
    OrderedGap (blend w p θ) s t u d := by
  have step (a b : QuartetTree X) (hab : ∀ i, d ≤ p i θ a - p i θ b) :
      d ≤ blend w p θ a - blend w p θ b := by
    unfold blend
    rw [← sum_sub_distrib]
    calc
      d = ∑ i, w i * d := by rw [← sum_mul,hw.2,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (hab i) (hw.1 i)
  exact ⟨step s u (fun i => (h i).1),step t s (fun i => (h i).2)⟩

open MeasureTheory

/-- `thm:uniform` Averaging over a compact latent law preserves the gap. -/
theorem integral_gap {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν] {r : K → V → ℝ}
    (hc : ∀ v, Continuous (fun k => r k v)) (hr : ∀ k, inRange (r k))
    (θ : MetricData E) (s t u : QuartetTree X) (d : ℝ)
    (h : ∀ m : Mode V, OrderedGap (factors N m θ) s t u d) :
    OrderedGap (mixedCF N ν r θ) s t u d := by
  have hi (a) : Integrable (fun k => localCF N (r k) θ a) ν := by
    unfold localCF displayCF
    refine integrable_finsetSum _ fun G _ => ?_
    by_cases ha : Displays (unroot G) a
    · simp only [ha, ↓reduceIte]
      exact integrable_kernel ν N hc hr θ G
    simp only [ha, ↓reduceIte]
    exact integrable_const _
  have step (a b) (hab : ∀ k, d ≤ localCF N (r k) θ a - localCF N (r k) θ b) :
      d ≤ mixedCF N ν r θ a - mixedCF N ν r θ b := by
    rw [integral_cf ν N hc hr,integral_cf ν N hc hr,← integral_sub (hi a) (hi b)]
    simpa using integral_mono (integrable_const d) ((hi a).sub (hi b)) hab
  have h' (k) : OrderedGap (localCF N (r k) θ) s t u d :=
    h (.coalescent fun v => ⟨r k v,hr k v⟩)
  exact ⟨step s u (fun k => (h' k).1),step t s (fun k => (h' k).2)⟩

end CorrelatedToB
