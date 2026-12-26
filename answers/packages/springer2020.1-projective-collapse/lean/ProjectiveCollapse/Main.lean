import ProjectiveCollapse.Defs

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ProjectiveCollapse

private theorem positive_product {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  ENNReal.mul_pos_iff.mpr ⟨ha, hb⟩

theorem history_topology (p : Fin 6) (j : Fin 3) :
    (geneHistory p j).quartet = pairTopology p := by
  fin_cases p <;> fin_cases j <;> decide

theorem abc_topology (p : Fin 3) : pairTopology (abcPair p) = p := by
  fin_cases p <;> decide

theorem early_ab_topology (j : Fin 3) : (geneHistory 0 j).quartet = 0 := by
  rw [history_topology]; rfl

theorem early_cd_topology (j : Fin 3) : (geneHistory 5 j).quartet = 0 := by
  rw [history_topology]; rfl

set_option maxHeartbeats 900000 in
theorem root_score_equal (q : Fin 3) (h : Weight) :
    rootScore q h = rootScore 0 h := by
  unfold rootScore
  simp only [history_topology]
  fin_cases q <;>
    simp [Fin.sum_univ_succ, pairTopology, add_assoc, add_comm, add_left_comm]

theorem abc_average_equal (q : Fin 3) (v : ℝ≥0∞) :
    abcAverage q v = (1/3 : ℝ≥0∞) * v := by
  unfold abcAverage
  simp only [abc_topology]
  simp

theorem background_equal (t : ℝ) (q : Fin 3) (h : Weight) :
    caterpillarBackground t q h = caterpillarBackground t 0 h := by
  simp only [caterpillarBackground, root_score_equal q h, abc_average_equal]

theorem caterpillar_decomposition (s t : ℝ) (q : Fin 3) (hq : q ≠ 0) (h : Weight) :
    caterpillarScore s t 0 h = caterpillarScore s t q h + caterpillarEarly s t h := by
  simp only [caterpillarScore, if_neg hq, ↓reduceIte, add_zero, background_equal t q h]

theorem balanced_decomposition (s t : ℝ) (q : Fin 3) (hq : q ≠ 0) (h : Weight) :
    balancedScore s t 0 h = balancedScore s t q h + balancedEarly s t h := by
  simp only [balancedScore, if_neg hq, ↓reduceIte, add_zero, root_score_equal q h]

theorem caterpillar_dominance (s t : ℝ) (q : Fin 3) (h : Weight) :
    caterpillarScore s t q h ≤ caterpillarScore s t 0 h := by
  by_cases hq : q = 0
  · subst q; exact le_rfl
  · rw [caterpillar_decomposition s t q hq h]
    exact le_add_right le_rfl

theorem balanced_dominance (s t : ℝ) (q : Fin 3) (h : Weight) :
    balancedScore s t q h ≤ balancedScore s t 0 h := by
  by_cases hq : q = 0
  · subst q; exact le_rfl
  · rw [balanced_decomposition s t q hq h]
    exact le_add_right le_rfl

theorem exp_interval_positive (r a b : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    0 < ProbabilityTheory.expMeasure r (Ioo a b) := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [MeasureTheory.withDensity_apply _ measurableSet_Ioo]
  apply (setLIntegral_pos_iff
    (ProbabilityTheory.measurable_gammaPDFReal 1 r).ennreal_ofReal).2
  have hv : 0 < (volume : Measure ℝ) (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  refine lt_of_lt_of_le hv (measure_mono ?_)
  intro x hx
  refine ⟨?_, hx⟩
  show ProbabilityTheory.gammaPDF 1 r x ≠ 0
  exact ne_of_gt (ENNReal.ofReal_pos.mpr
    (ProbabilityTheory.gammaPDFReal_pos (by norm_num) hr (lt_of_le_of_lt ha hx.1)))

theorem survival_positive (r t : ℝ) : 0 < survival r t := by
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem root_witness_positive (K : ℝ) (hK : 0 ≤ K) (η : ℝ≥0∞) (hη : 0 < η) :
    0 < rootWitness K η := by
  unfold rootWitness
  apply positive_product
  · exact positive_product (by norm_num) (positive_product hη
      (exp_interval_positive 1 (K+1) (K+2) (by norm_num) (by linarith) (by linarith)))
  · exact exp_interval_positive 3 0 1 (by norm_num) (by norm_num) (by norm_num)

/-- A positive tail of h gives a uniform root continuation witness, independent of r. -/
theorem root_continuation_lower (r K : ℝ) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (η : ℝ≥0∞) (h : Weight) (hh : ∀ l, K ≤ l → η ≤ h l) :
    rootWitness K η ≤ rootContinuation r h := by
  let A := Ioo (K+1) (K+2)
  let B := Ioo (0 : ℝ) 1
  have hz (x : ℝ) (hx : x ∈ B) :
      η * ProbabilityTheory.expMeasure 1 A ≤ avg 1 (fun z => h (r+x+2*z)) := by
    calc
      η * ProbabilityTheory.expMeasure 1 A
          = ∫⁻ z in A, η ∂ProbabilityTheory.expMeasure 1 := (setLIntegral_const A η).symm
      _ ≤ ∫⁻ z in A, h (r+x+2*z) ∂ProbabilityTheory.expMeasure 1 := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro z hz
        apply hh
        dsimp [A, B] at hx hz
        linarith [hx.1, hz.1]
      _ ≤ avg 1 (fun z => h (r+x+2*z)) := by
        apply lintegral_mono_set
        intro z hz
        dsimp [A] at hz
        show 0 < z
        linarith [hz.1]
  have hroot :
      (η * ProbabilityTheory.expMeasure 1 A) * ProbabilityTheory.expMeasure 3 B ≤
        rootChoice 0 r h := by
    calc
      (η * ProbabilityTheory.expMeasure 1 A) * ProbabilityTheory.expMeasure 3 B
          = ∫⁻ x in B, η * ProbabilityTheory.expMeasure 1 A
              ∂ProbabilityTheory.expMeasure 3 := (setLIntegral_const B _).symm
      _ ≤ ∫⁻ x in B, avg 1 (fun z => h (r+x+2*z))
              ∂ProbabilityTheory.expMeasure 3 := setLIntegral_mono' measurableSet_Ioo hz
      _ ≤ rootChoice 0 r h := by
        simp only [rootChoice, ↓reduceIte, avg]
        exact lintegral_mono_set (fun x hx => hx.1)
  calc
    rootWitness K η
        = (1/3 : ℝ≥0∞) * ((η * ProbabilityTheory.expMeasure 1 A) *
            ProbabilityTheory.expMeasure 3 B) := by simp only [rootWitness, A, B, mul_assoc]
    _ ≤ (1/3 : ℝ≥0∞) * rootChoice 0 r h := mul_le_mul_of_nonneg_left hroot zero_le
    _ ≤ rootContinuation r h := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact Finset.single_le_sum (f := fun j => rootChoice j r h) (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin 3))

theorem initial_root_lower (s : ℝ) (hs : 0 ≤ s) (K : ℝ) (hK : 0 ≤ K)
    (η : ℝ≥0∞) (h : Weight) (hh : ∀ l, K ≤ l → η ≤ h l) :
    rootWitness K η * ProbabilityTheory.expMeasure 1 (Ioo 0 s) ≤
      initialAvg s (fun u => rootContinuation (s-u) h) := by
  rw [← setLIntegral_const]
  apply setLIntegral_mono' measurableSet_Ioo
  intro u hu
  exact root_continuation_lower (s-u) K (by linarith [hu.2]) hK η h hh

theorem balanced_early_positive (s t : ℝ) (hs : 0 < s) (h : Weight)
    (hh : tailPositive h) : 0 < balancedEarly s t h := by
  obtain ⟨K,hK,η,hη,htail⟩ := hh
  have hi : 0 < initialAvg s (fun u => rootContinuation (s-u) h) :=
    lt_of_lt_of_le (positive_product (root_witness_positive K hK η hη)
      (exp_interval_positive 1 0 s (by norm_num) (by norm_num) hs))
      (initial_root_lower s hs.le K hK η h htail)
  exact lt_of_lt_of_le (positive_product (survival_positive 1 t) hi)
    (by unfold balancedEarly; exact le_add_right (le_add_right le_rfl))

theorem caterpillar_early_positive (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (h : Weight) (hh : tailPositive h) : 0 < caterpillarEarly s t h := by
  obtain ⟨K,hK,η,hη,htail⟩ := hh
  let c := survival 1 t * rootWitness K η
  have hc : 0 < c := positive_product (survival_positive 1 t) (root_witness_positive K hK η hη)
  have hl : c * ProbabilityTheory.expMeasure 1 (Ioo 0 s) ≤ caterpillarEarly s t h := by
    rw [← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_Ioo
    intro u hu
    calc
      c ≤ survival 1 t * rootContinuation (s-u+t) h := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact root_continuation_lower (s-u+t) K (by linarith [hu.2]) hK η h htail
      _ ≤ afterFirst t (s-u) h := by
        unfold afterFirst
        exact le_add_left le_rfl
  exact lt_of_lt_of_le (positive_product hc
    (exp_interval_positive 1 0 s (by norm_num) (by norm_num) hs)) hl

theorem threshold_tail_positive (τ : ℝ) : tailPositive (thresholdWeight τ) := by
  refine ⟨max τ 0, le_max_right _ _, 1, by norm_num, ?_⟩
  intro l hl
  simp only [thresholdWeight, if_pos (le_trans (le_max_left _ _) hl)]
  exact le_rfl

theorem poisson_tail_positive (rate : ℝ) (hrate : 0 < rate) : tailPositive (poissonWeight rate) := by
  refine ⟨1, by norm_num, ENNReal.ofReal (1-Real.exp (-rate)), ?_, ?_⟩
  · apply ENNReal.ofReal_pos.mpr
    have : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  · intro l hl
    apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (-rate*l) ≤ Real.exp (-rate) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact sub_le_sub_left he 1

theorem balanced_strict (s t : ℝ) (hs : 0 < s) (q : Fin 3) (hq : q ≠ 0)
    (h : Weight) (hh : tailPositive h) (hfinite : balancedScore s t q h ≠ ∞) :
    balancedScore s t q h < balancedScore s t 0 h := by
  rw [balanced_decomposition s t q hq h]
  exact ENNReal.lt_add_right hfinite (ne_of_gt (balanced_early_positive s t hs h hh))

theorem caterpillar_strict (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (q : Fin 3) (hq : q ≠ 0) (h : Weight) (hh : tailPositive h)
    (hfinite : caterpillarScore s t q h ≠ ∞) :
    caterpillarScore s t q h < caterpillarScore s t 0 h := by
  rw [caterpillar_decomposition s t q hq h]
  exact ENNReal.lt_add_right hfinite (ne_of_gt (caterpillar_early_positive s t hs ht h hh))

theorem path_exponential (rate : ℝ) (ls : List ℝ) :
    pathUnresolved (collapseProbability rate) ls = collapseProbability rate ls.sum := by
  induction ls with
  | nil => simp [pathUnresolved, collapseProbability]
  | cons a ls ih =>
    simp only [pathUnresolved, List.map_cons, List.prod_cons, List.sum_cons] at *
    rw [ih]
    simp only [collapseProbability, mul_add, Real.exp_add]

theorem collapse_probability_bounds (rate l : ℝ) (hrate : 0 ≤ rate) (hl : 0 ≤ l) :
    0 < collapseProbability rate l ∧ collapseProbability rate l ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    nlinarith

theorem poisson_path_retention (rate : ℝ) (ls : List ℝ) :
    1 - pathUnresolved (collapseProbability rate) ls = 1 - Real.exp (-rate * ls.sum) := by
  rw [path_exponential]
  rfl

theorem subdivision_iff (c : ℝ → ℝ) : subdivisionCompatible c ↔
    c 0 = 1 ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → c (x+y) = c x * c y := by
  constructor
  · intro hc
    constructor
    · simpa [pathUnresolved] using (hc [] (by simp)).symm
    · intro x y hx hy
      have h := hc [x,y] (by simp; exact ⟨hx,hy⟩)
      simpa [pathUnresolved] using h.symm
  · rintro ⟨h0,hadd⟩ ls
    induction ls with
    | nil => simp [pathUnresolved, h0]
    | cons a ls ih =>
      intro hs
      have ha : 0 ≤ a := hs a (by simp)
      have ht : ∀ x ∈ ls, 0 ≤ x := fun x hx => hs x (by simp [hx])
      have hsum : 0 ≤ ls.sum := List.sum_nonneg ht
      simp only [pathUnresolved, List.map_cons, List.prod_cons, List.sum_cons]
      rw [show (ls.map c).prod = c ls.sum from ih ht, hadd a ls.sum ha hsum]

theorem threshold_not_subdivision :
    ¬ subdivisionCompatible (fun x : ℝ => if x < 1 then 1 else 0) := by
  intro hc
  have h := hc [(3/4 : ℝ),3/4] (by norm_num)
  norm_num [pathUnresolved] at h

theorem profile_maximum {Q : Type*} [Fintype Q] [DecidableEq Q]
    (w : Q → Fin 3 → ℝ) (target candidate : Q → Fin 3)
    (h : ∀ q k, k ≠ target q → w q k < w q (target q))
    (hne : candidate ≠ target) :
    ∑ q, w q (candidate q) < ∑ q, w q (target q) := by
  have hex : ∃ q, candidate q ≠ target q := by
    by_contra hn
    apply hne
    funext q
    by_contra hq
    exact hn ⟨q,hq⟩
  obtain ⟨q,hq⟩ := hex
  apply Finset.sum_lt_sum
  · intro z hz
    by_cases he : candidate z = target z
    · rw [he]
    · exact (h z (candidate z) he).le
  · exact ⟨q, Finset.mem_univ q, h q (candidate q) hq⟩

end ProjectiveCollapse
