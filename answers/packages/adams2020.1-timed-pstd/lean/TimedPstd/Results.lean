import TimedPstd.Model

open MeasureTheory
open scoped ENNReal

namespace TimedPstd

variable {m k : ℕ}

private theorem scan_nonnegative (M : PulseModel m k) (events : List (ScanEvent m))
    (clades : List (Clade m)) (assignment : Clade m → Fin k) (epoch : ℕ) (now : ℝ) :
    0 ≤ scan M events clades assignment epoch now := by
  classical
  induction events generalizing clades assignment epoch now with
  | nil =>
    simp only [scan]
    split <;> norm_num
  | cons event more ih =>
    cases event with
    | boundary t =>
      simp only [scan]
      split
      · norm_num
      · apply mul_nonneg (Real.exp_pos _).le
        apply Finset.sum_nonneg
        intro next _
        split
        · exact mul_nonneg (List.prod_nonneg fun w hw => by
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
            exact M.kernel_nonneg _ _ _) (ih _ _ _ _)
        · exact le_rfl
    | merge t pair =>
      simp only [scan]
      split
      · norm_num
      · split
        · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (M.rates_pos _ _).le) (ih _ _ _ _)
        · exact le_rfl

private theorem positive_mul_congr {a b c : ℝ} (hc : 0 ≤ c) (h : 0 < a ↔ 0 < b) :
    0 < c * a ↔ 0 < c * b := by
  obtain hc | hc := hc.eq_or_lt
  · simp [← hc]
  simp only [mul_pos_iff_of_pos_left hc, h]

private theorem scan_support (M : PulseModel m k) (events events' : List (ScanEvent m))
    (hshape : events.map ScanEvent.shape = events'.map ScanEvent.shape)
    (clades : List (Clade m)) (assignment : Clade m → Fin k) (epoch : ℕ) (now now' : ℝ) :
    0 < scan M events clades assignment epoch now ↔
      0 < scan M events' clades assignment epoch now' := by
  classical
  induction events generalizing events' clades assignment epoch now now' with
  | nil =>
    cases events' <;> simp_all [scan]
  | cons event more ih =>
    cases events' with
    | nil => simp at hshape
    | cons event' more' =>
      obtain ⟨hhead, htail⟩ := List.cons.inj (by simpa only [List.map_cons] using hshape)
      cases event with
      | boundary t =>
        cases event' with
        | merge t' pair => simp [ScanEvent.shape] at hhead
        | boundary t' =>
          simp only [scan]
          split
          · rfl
          simp only [mul_pos_iff_of_pos_left (Real.exp_pos _)]
          have hnn (tt : ℝ) (rest : List (ScanEvent m)) (next : Clade m → Fin k) :
              0 ≤ (if ∀ c ∉ clades, next c = M.root then
                (clades.map fun c => M.kernel epoch (assignment c) (next c)).prod *
                  scan M rest clades next (epoch + 1) tt else 0) := by
            split
            · exact mul_nonneg (List.prod_nonneg fun w hw => by
                obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
                exact M.kernel_nonneg _ _ _) (scan_nonnegative M _ _ _ _ _)
            · exact le_rfl
          rw [Finset.sum_pos_iff_of_nonneg (fun x _ => hnn t more x),
              Finset.sum_pos_iff_of_nonneg (fun x _ => hnn t' more' x)]
          apply exists_congr
          intro next
          simp only [Finset.mem_univ, true_and]
          split
          · refine positive_mul_congr (List.prod_nonneg ?_) (ih _ htail _ _ _ _ _)
            intro w hw
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
            exact M.kernel_nonneg _ _ _
          · rfl
      | merge t pair =>
        cases event' with
        | boundary t' => simp [ScanEvent.shape] at hhead
        | merge t' pair' =>
          have hp : pair = pair' := Option.some.inj hhead
          subst pair'
          simp only [scan]
          split
          · rfl
          split
          · simp only [mul_pos_iff_of_pos_left
              (mul_pos (Real.exp_pos _) (M.rates_pos _ _))]
            exact ih _ htail _ _ _ _ _
          · rfl

private theorem chronological_shape (M : PulseModel m k) (g h : Genealogy m)
    (hs : sameCell M g h) :
    (chronological M g).map ScanEvent.shape = (chronological M h).map ScanEvent.shape := by
  obtain ⟨hg, hh, hbg, hbh, hrank, htime⟩ := hs
  have horder : ∀ i j : ScanIndex M,
      ((indexedEvent M g i).time ≤ (indexedEvent M g j).time) ↔
        (indexedEvent M h i).time ≤ (indexedEvent M h j).time := by
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        simp only [indexedEvent, ScanEvent.time, ← not_lt]
        exact not_congr (htime j _ (List.get_mem M.boundary i))
    | inr i =>
      cases j with
      | inl j =>
        simp only [indexedEvent, ScanEvent.time]
        have hng : g.2 i ≠ M.boundary.get j := fun he =>
          hbg i (he ▸ List.get_mem M.boundary j)
        have hnh : h.2 i ≠ M.boundary.get j := fun he =>
          hbh i (he ▸ List.get_mem M.boundary j)
        simpa only [le_iff_lt_or_eq, hng, hnh, or_false] using htime i _ (List.get_mem M.boundary j)
      | inr j =>
        simp only [indexedEvent, ScanEvent.time, hg.2.2.le_iff_le, hh.2.2.le_iff_le]
  have hidx : orderedIndices M g = orderedIndices M h := by
    unfold orderedIndices
    congr 1
    funext i j
    by_cases hg : (indexedEvent M g i).time ≤ (indexedEvent M g j).time
    · simp [hg, (horder i j).mp hg]
    · simp [hg, (not_congr (horder i j)).mp hg]
  simp only [chronological, List.map_map, hidx]
  apply List.map_congr_left
  intro i _
  cases i <;> simp [Function.comp_apply, indexedEvent, ScanEvent.shape, hrank]

theorem density_cell_support (M : PulseModel m k) (g h : Genealogy m)
    (hs : sameCell M g h) :
    (0 < density M g ↔ 0 < density M h) := by
  classical
  simp only [density, ite_eq_left hs.1, ite_eq_left hs.2.1]
  exact scan_support M _ _ (chronological_shape M g h hs) _ _ _ _ _

theorem density_nonnegative (M : PulseModel m k) (g : Genealogy m) : 0 ≤ density M g := by
  classical
  unfold density
  split
  · exact scan_nonnegative _ _ _ _ _ _
  · exact le_rfl

theorem mixture_hScore_integrand (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) / 2 * hScore (p / (p + q)) = (Real.sqrt p - Real.sqrt q)^2 / 2 := by
  by_cases hsum : p + q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0]
  have hs : 0 < p + q := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hsum)
  have hr : 1 - p / (p + q) = q / (p + q) := by field_simp; ring
  have hmul : p / (p + q) * (q / (p + q)) = (p * q) / (p + q)^2 := by
    field_simp
  rw [hScore, hr, hmul, Real.sqrt_div (mul_nonneg hp hq), Real.sqrt_mul hp, Real.sqrt_sq hs.le]
  have hpoly : (Real.sqrt p - Real.sqrt q)^2 = p + q - 2 * Real.sqrt p * Real.sqrt q := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  rw [hpoly]
  field_simp

theorem hellinger_mixture_expectation (p q : Genealogy m → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, 0 ≤ q g) :
    (∫ g, mixture p q g * hScore (p g / (p g + q g)) ∂ reference m) = hellingerSq p q := by
  unfold hellingerSq
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => mixture_hScore_integrand (p g) (q g) (hp g) (hq g))

theorem hScore_range (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ hScore r ∧ hScore r ≤ 1 := by
  have hk : 0 ≤ r * (1 - r) := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  have ht := Real.sq_sqrt hk
  have hn := Real.sqrt_nonneg (r * (1 - r))
  have hh : Real.sqrt (r * (1 - r)) ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith [sq_nonneg (r - 1/2)]
  unfold hScore
  constructor <;> linarith

private theorem adjustedKl_nonnegative (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * Real.log (p / q) - p + q := by
  obtain hp | hp := hp.eq_or_lt
  · simp [← hp, hq.le]
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have h' := mul_le_mul_of_nonneg_left h hp.le
  have he : p * (q / p - 1) = q - p := by field_simp
  rw [he, Real.log_div hq.ne' hp.ne'] at h'
  rw [Real.log_div hp.ne' hq.ne']
  linarith

theorem mixture_jsScore_integrand (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p + q) / 2 * jsScore (p / (p + q)) =
      (p * Real.log (p / ((p + q) / 2)) - p + (p + q) / 2 +
        (q * Real.log (q / ((p + q) / 2)) - q + (p + q) / 2)) / 2 := by
  by_cases hsum : p + q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0]
  have hlog (x : ℝ) (hx : 0 ≤ x) :
      x * Real.log (x / ((p + q) / 2)) =
        x * Real.log 2 + x * Real.log (x / (p + q)) := by
    obtain hx | hx := hx.eq_or_lt
    · simp [← hx]
    rw [show x / ((p + q) / 2) = 2 * (x / (p + q)) by field_simp,
      Real.log_mul (by norm_num) (div_ne_zero hx.ne' hsum)]
    ring
  have hr : 1 - p / (p + q) = q / (p + q) := by field_simp; ring
  rw [jsScore, hr, hlog p hp, hlog q hq]
  field_simp
  ring

theorem jsScore_range (r : ℝ) (h : 0 ≤ r ∧ r ≤ 1) :
    0 ≤ jsScore r ∧ jsScore r ≤ Real.log 2 := by
  have hsum : r + (1 - r) = 1 := by ring
  have hm := mixture_jsScore_integrand r (1 - r) h.1 (sub_nonneg.mpr h.2)
  rw [hsum, div_one] at hm
  refine ⟨?_, ?_⟩
  · linarith [adjustedKl_nonnegative r (1/2) h.1 (by norm_num),
      adjustedKl_nonnegative (1-r) (1/2) (sub_nonneg.mpr h.2) (by norm_num)]
  · unfold jsScore
    have h₁ : r * Real.log r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h.1 (Real.log_nonpos h.1 h.2)
    have h₂ : (1-r) * Real.log (1-r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2)
        (Real.log_nonpos (sub_nonneg.mpr h.2) (by linarith))
    linarith

theorem kl_top_of_positive_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p q : α → ℝ) (s : Set α) (hs : MeasurableSet s) (hm : μ s ≠ 0)
    (hp : ∀ x ∈ s, 0 < p x) (hq : ∀ x ∈ s, q x = 0) :
    (∫⁻ x, klMass (p x) (q x) ∂μ) = ⊤ := by
  apply top_unique
  calc
    ⊤ = ∫⁻ x, s.indicator (fun _ => (⊤ : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, ENNReal.top_mul hm]
    _ ≤ _ := lintegral_mono fun x => by
      by_cases hx : x ∈ s
      · simp [Set.indicator_of_mem hx, klMass, hp x hx, hq x hx]
      · simp [Set.indicator_of_notMem hx]

private theorem shiftedExp_pos (a rate t : ℝ) (hr : 0 < rate) :
    0 < shiftedExp a rate t ↔ a < t := by
  by_cases h : a < t
  · simp [shiftedExp, h, mul_pos hr (Real.exp_pos _)]
  · simp [shiftedExp, h]

theorem shifted_exponential_forward_infinite (a b rate : ℝ) (hab : a < b) (hr : 0 < rate) :
    (∫⁻ t : ℝ, klMass (shiftedExp a rate t) (shiftedExp b rate t)) = ⊤ := by
  refine kl_top_of_positive_zero volume _ _ (Set.Ioo a b) measurableSet_Ioo ?_ ?_ ?_
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  · intro t ht
    exact (shiftedExp_pos _ _ _ hr).mpr ht.1
  · intro t ht
    simp [shiftedExp, not_lt.mpr ht.2.le]

private theorem shiftedExp_indicator (a rate : ℝ) :
    shiftedExp a rate = (Set.Ioi a).indicator (fun t => (rate * Real.exp (rate * a)) * Real.exp (-rate * t)) := by
  funext t
  by_cases ht : a < t
  · rw [shiftedExp, ite_eq_left ht, Set.indicator_of_mem ht, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · simp [shiftedExp, ht]

private theorem shiftedExp_integrable (a rate : ℝ) (hr : 0 < rate) :
    Integrable (shiftedExp a rate) := by
  rw [shiftedExp_indicator, integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) a).const_mul _

theorem shifted_exponential_normalized (a rate : ℝ) (hr : 0 < rate) :
    (∫ t : ℝ, shiftedExp a rate t) = 1 := by
  rw [shiftedExp_indicator, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  have hcancel : Real.exp (rate * a) * Real.exp (-rate * a) = 1 := by
    rw [← Real.exp_add, show rate * a + -rate * a = 0 by ring, Real.exp_zero]
  field_simp [hr.ne']
  simpa only [neg_mul] using hcancel

private theorem shifted_ratio (a b rate t : ℝ) (hab : a < b) (hbt : b < t) :
    shiftedExp a rate t = Real.exp (-rate * (b - a)) * shiftedExp b rate t := by
  rw [shiftedExp, shiftedExp, ite_eq_left (hab.trans hbt), ite_eq_left hbt,
    mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem shifted_exponential_hellinger (a b rate : ℝ) (hab : a < b) (hr : 0 < rate) :
    (∫ t : ℝ, (Real.sqrt (shiftedExp a rate t) -
        Real.sqrt (shiftedExp b rate t))^2 / 2) = 1 - Real.exp (-rate * (b - a) / 2) := by
  have hnn (z t : ℝ) : 0 ≤ shiftedExp z rate t := by
    unfold shiftedExp
    split <;> positivity
  let c := Real.exp (-rate * (b - a) / 2)
  have haff (t : ℝ) :
      Real.sqrt (shiftedExp a rate t) * Real.sqrt (shiftedExp b rate t) =
        c * shiftedExp b rate t := by
    by_cases ht : b < t
    · rw [shifted_ratio a b rate t hab ht, Real.sqrt_mul (Real.exp_pos _).le,
          Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, mul_assoc, Real.mul_self_sqrt (hnn b t)]
      congr 2
      ring
    · simp [shiftedExp, ht]
  have he (t : ℝ) :
      (Real.sqrt (shiftedExp a rate t) - Real.sqrt (shiftedExp b rate t))^2 / 2 =
        (shiftedExp a rate t + shiftedExp b rate t) / 2 - c * shiftedExp b rate t := by
    nlinarith [Real.sq_sqrt (hnn a t), Real.sq_sqrt (hnn b t), haff t]
  have hi₁ := shiftedExp_integrable a rate hr
  have hi₂ := shiftedExp_integrable b rate hr
  simp_rw [he]
  have ha : Integrable (fun t => (shiftedExp a rate t + shiftedExp b rate t) / 2) :=
    (hi₁.add hi₂).div_const 2
  have hb : Integrable (fun t => c * shiftedExp b rate t) := hi₂.const_mul c
  rw [integral_sub ha hb, integral_div, integral_add hi₁ hi₂, integral_const_mul,
    shifted_exponential_normalized a rate hr, shifted_exponential_normalized b rate hr]
  ring

theorem shifted_exponential_reverse_kl (a b rate : ℝ) (hab : a < b) (hr : 0 < rate) :
    (∫⁻ t : ℝ, klMass (shiftedExp b rate t) (shiftedExp a rate t)) =
      ENNReal.ofReal (rate * (b - a)) := by
  let d := rate * (b - a)
  let k := fun t => (d - 1) * shiftedExp b rate t + shiftedExp a rate t
  have hreal (t : ℝ) :
      shiftedExp b rate t * Real.log (shiftedExp b rate t / shiftedExp a rate t) -
          shiftedExp b rate t + shiftedExp a rate t = k t := by
    by_cases ht : b < t
    · have hpos := (shiftedExp_pos b rate t hr).mpr ht
      have hratio : Real.log (shiftedExp b rate t / shiftedExp a rate t) = d := by
        rw [shifted_ratio a b rate t hab ht]
        rw [show shiftedExp b rate t /
          (Real.exp (-rate * (b - a)) * shiftedExp b rate t) = (Real.exp (-d))⁻¹ by
          unfold d
          rw [neg_mul]
          field_simp [hpos.ne']]
        rw [Real.log_inv, Real.log_exp, neg_neg]
      rw [hratio]
      unfold k
      ring
    · have hb : shiftedExp b rate t = 0 := by simp [shiftedExp, ht]
      simp [k, hb]
  have hnn (z t : ℝ) : 0 ≤ shiftedExp z rate t := by
    unfold shiftedExp
    split <;> positivity
  have hk (t : ℝ) : 0 ≤ k t := by
    by_cases ht : a < t
    · rw [← hreal]
      exact adjustedKl_nonnegative _ _ (hnn b t) ((shiftedExp_pos _ _ _ hr).mpr ht)
    · have hb : ¬ b < t := fun h => ht (hab.trans h)
      simp [k, shiftedExp, ht, hb]
  have hmass (t : ℝ) : klMass (shiftedExp b rate t) (shiftedExp a rate t) =
      ENNReal.ofReal (k t) := by
    rw [← hreal]
    by_cases ht : a < t
    · have ha := (shiftedExp_pos a rate t hr).mpr ht
      by_cases hb : shiftedExp b rate t = 0 <;> simp [klMass, ha.ne', hb]
    · have hb : ¬ b < t := fun h => ht (hab.trans h)
      simp [klMass, shiftedExp, ht, hb]
  simp_rw [hmass]
  have hi₁ := shiftedExp_integrable a rate hr
  have hi₂ := shiftedExp_integrable b rate hr
  have hint : Integrable k := (hi₂.const_mul (d - 1)).add hi₁
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hk)]
  congr 1
  unfold k
  rw [integral_add (hi₂.const_mul _) hi₁, integral_const_mul,
    shifted_exponential_normalized a rate hr, shifted_exponential_normalized b rate hr]
  ring

theorem shifted_exponential_comparison (a b rate : ℝ) (hab : a < b) (hr : 0 < rate) :
    (∫ t : ℝ, (Real.sqrt (shiftedExp a rate t) -
               Real.sqrt (shiftedExp b rate t)) ^ 2 / 2) =
      1 - Real.exp (-rate * (b - a) / 2) ∧
    (∫⁻ t : ℝ, klMass (shiftedExp a rate t) (shiftedExp b rate t)) = ⊤ ∧
    (∫⁻ t : ℝ, klMass (shiftedExp b rate t) (shiftedExp a rate t)) =
      ENNReal.ofReal (rate * (b - a)) := by
  exact ⟨shifted_exponential_hellinger a b rate hab hr,
    shifted_exponential_forward_infinite a b rate hab hr,
    shifted_exponential_reverse_kl a b rate hab hr⟩

private noncomputable def adjustedKl (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

private theorem normalized_integrable (p : Genealogy m → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hpm : Measurable p)
    (hp1 : (∫⁻ g, ENNReal.ofReal (p g) ∂ reference m) = 1) :
    Integrable p (reference m) := by
  refine ⟨hpm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hp), hp1]
  exact ENNReal.one_lt_top

private theorem adjustedKl_bounded (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 2 * y) :
    0 ≤ adjustedKl x y ∧ adjustedKl x y ≤ x * Real.log 2 + y := by
  by_cases h : x = 0
  · simp [adjustedKl, h, hy]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have hy' : 0 < y := by linarith
  have hlog : Real.log (x / y) ≤ Real.log 2 := by
    apply Real.log_le_log (div_pos hx' hy')
    exact (div_le_iff₀ hy').mpr hxy
  exact ⟨adjustedKl_nonnegative x y hx hy',
    by unfold adjustedKl; linarith [mul_le_mul_of_nonneg_left hlog hx]⟩

private theorem adjustedKl_integrable (p q : Genealogy m → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, 0 ≤ q g)
    (hpm : Measurable p) (hqm : Measurable q)
    (hi : Integrable p (reference m)) (hj : Integrable q (reference m)) :
    Integrable (fun g => adjustedKl (p g) (mixture p q g)) (reference m) := by
  have hiM : Integrable (mixture p q) (reference m) := (hi.add hj).div_const 2
  refine ((hi.mul_const (Real.log 2)).add hiM).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold adjustedKl mixture
    fun_prop
  · refine Filter.Eventually.of_forall fun g => ?_
    have hg := adjustedKl_bounded (p g) (mixture p q g) (hp g)
      (div_nonneg (add_nonneg (hp g) (hq g)) (by norm_num)) (by change p g ≤ 2 * ((p g + q g) / 2); linarith [hq g])
    change ‖adjustedKl (p g) (mixture p q g)‖ ≤ p g * Real.log 2 + mixture p q g
    simpa only [Real.norm_eq_abs, abs_of_nonneg hg.1] using hg.2

private theorem kl_eq_adjusted_mixture (p q : Genealogy m → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, 0 ≤ q g)
    (hi : Integrable (fun g => adjustedKl (p g) (mixture p q g)) (reference m)) :
    directedKL p (mixture p q) =
      ENNReal.ofReal (∫ g, adjustedKl (p g) (mixture p q g) ∂ reference m) := by
  have hnonneg (g : Genealogy m) : 0 ≤ adjustedKl (p g) (mixture p q g) :=
    (adjustedKl_bounded _ _ (hp g) (div_nonneg (add_nonneg (hp g) (hq g)) (by norm_num))
      (by change p g ≤ 2 * ((p g + q g) / 2); linarith [hq g])).1
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnonneg)]
  unfold directedKL
  apply lintegral_congr
  intro g
  by_cases h : mixture p q g = 0
  · have hpg : p g = 0 := by
      have hqg := hq g
      have hpp := hp g
      unfold mixture at h
      linarith
    simp [klMass, adjustedKl, h, hpg]
  · by_cases hpg : p g = 0 <;> simp [klMass, adjustedKl, h, hpg]

theorem mixture_estimators (p q : Genealogy m → ℝ)
    (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, 0 ≤ q g)
    (hpm : Measurable p) (hqm : Measurable q)
    (hp1 : (∫⁻ g, ENNReal.ofReal (p g) ∂ reference m) = 1)
    (hq1 : (∫⁻ g, ENNReal.ofReal (q g) ∂ reference m) = 1) :
    let r := fun g => p g / (p g + q g)
    (∫ g, mixture p q g * hScore (r g) ∂ reference m) = hellingerSq p q ∧
    (∫ g, mixture p q g * jsScore (r g) ∂ reference m) =
      ((directedKL p (mixture p q) + directedKL q (mixture p q)) / 2).toReal := by
  dsimp only
  constructor
  · exact hellinger_mixture_expectation p q hp hq
  have hi := normalized_integrable p hp hpm hp1
  have hj := normalized_integrable q hq hqm hq1
  have hswap : mixture q p = mixture p q := by
    funext g
    simp [mixture, add_comm]
  let f := fun g => adjustedKl (p g) (mixture p q g)
  let k := fun g => adjustedKl (q g) (mixture p q g)
  have hf : Integrable f (reference m) := adjustedKl_integrable p q hp hq hpm hqm hi hj
  have hk : Integrable k (reference m) := by
    simpa only [hswap] using adjustedKl_integrable q p hq hp hqm hpm hj hi
  have hfn (g : Genealogy m) : 0 ≤ f g :=
    (adjustedKl_bounded _ _ (hp g) (div_nonneg (add_nonneg (hp g) (hq g)) (by norm_num))
      (by change p g ≤ 2 * ((p g + q g) / 2); linarith [hq g])).1
  have hkn (g : Genealogy m) : 0 ≤ k g :=
    (adjustedKl_bounded _ _ (hq g) (div_nonneg (add_nonneg (hp g) (hq g)) (by norm_num))
      (by change q g ≤ 2 * ((p g + q g) / 2); linarith [hp g])).1
  have hkp : directedKL q (mixture p q) = ENNReal.ofReal (∫ g, k g ∂ reference m) := by
    simpa only [hswap] using kl_eq_adjusted_mixture q p hq hp (hswap.symm ▸ hk)
  rw [kl_eq_adjusted_mixture p q hp hq hf, hkp, ENNReal.toReal_div, ENNReal.toReal_add
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (integral_nonneg hfn),
    ENNReal.toReal_ofReal (integral_nonneg hkn)]
  have hpoint (g : Genealogy m) :
      mixture p q g * jsScore (p g / (p g + q g)) = (f g + k g) / 2 :=
    mixture_jsScore_integrand (p g) (q g) (hp g) (hq g)
  simp_rw [hpoint]
  rw [integral_div, integral_add hf hk]
  norm_num

end TimedPstd
