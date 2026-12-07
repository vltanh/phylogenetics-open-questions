module

public import FragmentMixture.Defs
import all FragmentMixture.Defs

public section

open scoped BigOperators

namespace FragmentMixture

/-- Theorem 1, the original fast fragment boundary probabilities. -/
theorem tkf_boundary_rows (birth death time : ℝ) (hb : 0 < birth)
    (hd : birth < death) (ht : 0 < time) (a : Kind) :
    (∀ b, 0 ≤ tkfBoundary birth death time a b) ∧
    (∑ b, tkfBoundary birth death time a b) = 1 := by
  let v := birth/death
  let z := Real.exp (-death*time)
  let y := Real.exp (-(death-birth)*time)
  let beta := (1-y)/(death-birth*y)
  let u := birth*beta
  let d := death*beta/(1-z)
  let remaining := if a = 2 then d else 1-u
  have hd0 : 0 < death := hb.trans hd
  have hv0 : 0 ≤ v := div_nonneg hb.le hd0.le
  have hv1 : v ≤ 1 := (div_le_one hd0).mpr hd.le
  have hvd : v*death = birth := div_mul_cancel₀ _ hd0.ne'
  have hz0 : 0 < z := Real.exp_pos _
  have hy0 : 0 < y := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden : 0 < death-birth*y := by
    have hh := mul_le_of_le_one_right hb.le hy1.le
    linarith
  have hbeta : 0 ≤ beta := div_nonneg (sub_nonneg.mpr hy1.le) hden.le
  have hu0 : 0 ≤ u := mul_nonneg hb.le hbeta
  have hu1 : u ≤ 1 := by
    change birth*((1-y)/(death-birth*y)) ≤ 1
    rw [mul_div_assoc']
    apply (div_le_one hden).mpr
    linarith
  have hd_0 : 0 ≤ d := div_nonneg (mul_nonneg hd0.le hbeta) (sub_nonneg.mpr hz1.le)
  have chord : Real.exp (-birth*time) ≤ (1-v)+v*z := by
    have h := convexOn_exp.2
      (show (0 : ℝ) ∈ Set.univ from Set.mem_univ _)
      (show (-death*time : ℝ) ∈ Set.univ from Set.mem_univ _)
      (sub_nonneg.mpr hv1) hv0 (show (1-v)+v=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
    have he : -birth*time = v*(-death*time) := by
      rw [show birth = v*death from hvd.symm]
      ring
    rw [he]
    exact h
  have hmul : y * Real.exp (-birth*time) = z := by
    change Real.exp (-(death-birth)*time) * Real.exp (-birth*time) = Real.exp (-death*time)
    rw [← Real.exp_add]
    congr 1
    ring
  have hbound : death*z ≤ (death-birth)*y + birth*y*z := calc
    death*z = death*(y*Real.exp (-birth*time)) := by rw [hmul]
    _ ≤ death*(y*((1-v)+v*z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left chord hy0.le) hd0.le
    _ = (death-v*death)*y + (v*death)*y*z := by ring
    _ = _ := by rw [hvd]
  have hd_1 : d ≤ 1 := by
    change death*((1-y)/(death-birth*y))/(1-z) ≤ 1
    rw [mul_div_assoc']
    apply (div_le_one (sub_pos.mpr hz1)).mpr
    apply (div_le_iff₀ hden).mpr
    linear_combination hbound
  have hr0 : 0 ≤ remaining := by
    by_cases ha : a = 2 <;> simp [remaining,ha,hd_0,hu1]
  have hr1 : remaining ≤ 1 := by
    by_cases ha : a = 2 <;> simp [remaining,ha,hd_1,hu0]
  have hrow (b : Kind) : tkfBoundary birth death time a b =
      if b = 3 then 1-remaining else remaining *
        (if b = 0 then 1-v else if b = 1 then v*z else v*(1-z)) := rfl
  constructor
  · intro b
    rw [hrow]
    split_ifs
    · exact sub_nonneg.mpr hr1
    · exact mul_nonneg hr0 (sub_nonneg.mpr hv1)
    · exact mul_nonneg hr0 (mul_nonneg hv0 hz0.le)
    · exact mul_nonneg hr0 (mul_nonneg hv0 (sub_nonneg.mpr hz1.le))
  · simp_rw [hrow]
    norm_num [Fin.sum_univ_succ]
    ring

private theorem entry_sum {K : ℕ} (p : Parameters K) (hw : ∑ i, p.fraction i = 1)
    (f : Kind → ℝ) : (∑ t : State K, entry p t * f (kind t)) = ∑ a, f a := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [entry, kind, Fintype.sum_unique, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, hw, one_mul]
  rfl

/-- Theorem 1, correctly length-biased stationarity of the column chain. -/
theorem stationary_lift {K : ℕ} (p : Parameters K) (valid : p.Valid) :
    (∀ s, ∑ t, transition p s t = 1) ∧ (∑ s, stationary p s) = 1 ∧
    (∀ t, ∑ s, stationary p s * transition p s t = stationary p t) := by
  classical
  obtain ⟨_hB,hrows,hvisit,hvisits,hbalance,hslow0,hslow1,hfast,hpositive,hw⟩ := valid
  have hstop (s : State K) : 0 < stop p s := by
    cases s with
    | inl i => simpa [stop,continuation] using sub_pos.mpr hslow1
    | inr ij => simpa [stop,continuation] using sub_pos.mpr (hfast ij.2).2
  have hstop_le (s : State K) : stop p s ≤ 1 := by
    cases s with
    | inl i => simpa [stop,continuation] using hslow0
    | inr ij => simpa [stop,continuation] using (hfast ij.2).1
  have hentry (s : State K) : 0 ≤ entry p s := by
    cases s with
    | inl i => simp [entry]
    | inr ij => exact (hpositive ij.2).le
  have hweight (s : State K) : 0 ≤ p.visits (kind s) * entry p s :=
    mul_nonneg (hvisit (kind s)) (hentry s)
  have hz : 0 < normalizer p := by
    have hge : 1 ≤ normalizer p := by
      unfold normalizer
      rw [← hvisits, ← entry_sum p hw p.visits]
      apply Finset.sum_le_sum
      intro s _
      rw [mul_comm (entry p s)]
      exact (le_div_iff₀ (hstop s)).mpr
        (mul_le_of_le_one_right (hweight s) (hstop_le s))
    linarith
  constructor
  · intro s
    unfold transition
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ s)]
    simp_rw [mul_assoc (stop p s), ← Finset.mul_sum]
    simp_rw [mul_comm (p.boundary (kind s) _)]
    rw [entry_sum p hw (p.boundary (kind s)), hrows, mul_one]
    unfold stop
    ring
  constructor
  · unfold stationary
    simp_rw [← div_div]
    rw [← Finset.sum_div]
    change normalizer p / normalizer p = 1
    exact div_self hz.ne'
  · intro t
    have hflow (s : State K) : stationary p s * stop p s =
        p.visits (kind s) * entry p s / normalizer p := by
      unfold stationary
      field_simp [(hstop s).ne', hz.ne']
    unfold transition
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ t)]
    have hborder :
        (∑ s, stationary p s * (stop p s * p.boundary (kind s) (kind t) * entry p t)) =
          stationary p t * stop p t := by
      simp_rw [← mul_assoc, hflow]
      rw [← Finset.sum_mul]
      rw [show (∑ s : State K,
          p.visits (kind s) * entry p s / normalizer p * p.boundary (kind s) (kind t)) =
            (∑ a, p.visits a * p.boundary a (kind t)) / normalizer p by
        conv_rhs => rw [← entry_sum p hw (fun a => p.visits a * p.boundary a (kind t))]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro s _
        ring]
      rw [hbalance]
      ring
    rw [hborder]
    unfold stop
    ring

/-- Theorem 2, compressed forward recurrence equals the direct likelihood. -/
theorem compressed_likelihood {K : ℕ} (p : Parameters K) (emit : Emissions) (x : Coord) :
    likelihood p emit true x = likelihood p emit false x := by
  classical
  have group (F : Grid K) (z : Coord) (s : State K) :
      (∑ a, exits p F z a * p.boundary a (kind s)) =
        ∑ t, F z t * stop p t * p.boundary (kind t) (kind s) := by
    unfold exits
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp [eq_comm]
  have step (F : Grid K) (z : Coord) (s : State K) :
      compressedStep p emit F z s = denseStep p emit F z s := by
    unfold compressedStep denseStep
    cases predecessor (kind s) z with
    | none => rfl
    | some y =>
      by_cases h : y = (0,0)
      · simp [h]
      · simp only [h, ite_false, group]
        congr 1
        unfold transition
        simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s), Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro t _
          ring
  have equal (n : ℕ) : forward p emit true n = forward p emit false n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext z s
      simp only [forward, ite_true, Bool.false_eq_true, ite_false, ih]
      exact step _ _ _
  simp only [likelihood,equal]

/-- Theorem 2, sufficient statistics aggregate through the same subtype factorization. -/
theorem compressed_boundary_count {K : ℕ} (p : Parameters K)
    (forwardAt future : State K → ℝ) (a b : Kind) :
    denseBoundaryCount p forwardAt future a b = compressedBoundaryCount p forwardAt future a b := by
  classical
  unfold denseBoundaryCount compressedBoundaryCount suffixTotals
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hs : kind s = a <;> by_cases ht : kind t = b <;> simp [hs,ht]
  ring

/-- Monotonicity of a finite same-support complete-data update. -/
theorem gem_monotone {T : Type} [Fintype T] (old new : T → ℝ)
    (old_pos : ∀ x, 0 < old x) (new_pos : ∀ x, 0 < new x)
    (gain : 0 ≤ expectedGain old new) : (∑ x, old x) ≤ ∑ x, new x := by
  classical
  cases isEmpty_or_nonempty T with
  | inl h => simp [Finset.univ_eq_empty]
  | inr h =>
    have htotal : 0 < ∑ x, old x := Finset.sum_pos
      (fun x _ => old_pos x) Finset.univ_nonempty
    have hlog (x : T) : Real.log (new x) - Real.log (old x) ≤ new x / old x - 1 := by
      rw [← Real.log_div (new_pos x).ne' (old_pos x).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (new_pos x) (old_pos x))
    have hupper : expectedGain old new ≤ (∑ x, new x) / (∑ x, old x) - 1 := by
      unfold expectedGain
      calc
        _ ≤ ∑ x, (old x / ∑ u, old u) * (new x / old x - 1) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hlog x)
            (div_nonneg (old_pos x).le htotal.le))
        _ = ∑ x, (new x / (∑ u, old u) - old x / (∑ u, old u)) := by
          apply Finset.sum_congr rfl
          intro x _
          field_simp [(old_pos x).ne', htotal.ne']
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, div_self htotal.ne']
    have hratio : 1 ≤ (∑ x, new x) / (∑ x, old x) := by linarith
    simpa using (le_div_iff₀ htotal).mp hratio

/-- Positive one-node quadrature for the length-biased beta law. -/
theorem beta_quadrature_one (alpha gamma : ℝ) (ha : 0 < alpha) (hg : 1 < gamma) :
    ∃ node weight : Fin 1 → ℝ,
      (∀ j, 0 < node j ∧ node j < 1 ∧ 0 < weight j) ∧
      (∀ j : ℕ, j < 2 → mixtureMoment node weight j = betaBiasedMoment alpha gamma j) := by
  have denominator : 0 < alpha + gamma - 1 := by linarith
  refine ⟨fun _ => alpha / (alpha + gamma - 1), fun _ => 1, ?_, ?_⟩
  · intro j
    exact ⟨div_pos ha denominator, (div_lt_one denominator).mpr (by linarith), by norm_num⟩
  · intro j hj
    interval_cases j <;> norm_num [mixtureMoment,betaBiasedMoment,Finset.prod_range_succ]

/-- The two-node quadrature for the uniform length-biased law of Beta(1,2). -/
theorem beta12_quadrature_two :
    ∃ node weight : Fin 2 → ℝ,
      (∀ j, 0 < node j ∧ node j < 1 ∧ 0 < weight j) ∧
      (∀ j : ℕ, j < 4 → mixtureMoment node weight j = betaBiasedMoment 1 2 j) := by
  let a := Real.sqrt 3 / 6
  have ha : a^2 = 1/12 := by
    dsimp [a]
    rw [div_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hpos : 0 ≤ a := by dsimp [a]; positivity
  have hb : a < 1/2 := by
    by_contra! h
    nlinarith [sq_nonneg (a-1/2)]
  refine ⟨![1/2-a,1/2+a], fun _ => 1/2, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp <;> constructor <;> linarith
  · intro j hj
    interval_cases j <;> norm_num [mixtureMoment,Fin.sum_univ_two,betaBiasedMoment,
      Finset.prod_range_succ] <;> nlinarith [ha]

/-- Theorem 3, the discrete fresh-fragment law has the same length-biased weights. -/
theorem quadrature_reweighting {K : ℕ} (node weight : Fin K → ℝ)
    (positive : ∀ j, 0 ≤ node j ∧ node j < 1) (_normalized : ∑ j, weight j = 1)
    (bias : ℝ) (hb : 0 < bias) (first : bias = ∑ j, weight j * (1 - node j)) :
    (∑ j, freshWeights node weight bias j) = 1 ∧
    (∀ j, freshWeights node weight bias j / (1 - node j) = weight j / bias) := by
  constructor
  · simp only [freshWeights, ← Finset.sum_div, ← first, div_self hb.ne']
  · intro j
    have hj : 1 - node j ≠ 0 := by linarith [(positive j).2]
    unfold freshWeights
    field_simp

/-- Theorem 3, finite-window likelihood factors are preserved, including censoring. -/
theorem matched_window {K : ℕ} (node weight : Fin K → ℝ) (moment : ℕ → ℝ)
    (bias : ℝ) (H : ℕ) (matched : ∀ j ≤ H, mixtureMoment node weight j = moment j)
    (runs : List Run) (allowed : ∀ run ∈ runs, run.earlierLetters + run.edge.degree ≤ H) :
    (runs.map (runTerm node weight bias)).prod = (runs.map (momentRun moment bias)).prod := by
  have single (run : Run) (h : run.earlierLetters + run.edge.degree ≤ H) :
      runTerm node weight bias run = momentRun moment bias run := by
    obtain ⟨edge,j⟩ := run
    change j + edge.degree ≤ H at h
    have h0 := matched j (by omega)
    cases edge with
    | initialCensored =>
      simpa [runTerm,momentRun,RunEdge.degree,mixtureMoment] using (congrArg (fun x => x / bias) h0)
    | initialExited | freshCensored =>
      simp only [RunEdge.degree] at h
      have h1 := matched (j+1) h
      simp only [runTerm,momentRun,RunEdge.degree]
      change _ / bias = (moment j - moment (j+1)) / bias
      rw [← h0, ← h1]
      congr 1
      unfold mixtureMoment
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    | freshExited =>
      simp only [RunEdge.degree] at h
      have h1 := matched (j+1) (by omega)
      have h2 := matched (j+2) h
      simp only [runTerm,momentRun,RunEdge.degree]
      change _ / bias = (moment j - 2 * moment (j+1) + moment (j+2)) / bias
      rw [← h0, ← h1, ← h2]
      congr 1
      unfold mixtureMoment
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ (node i) (j+1), pow_succ (node i) j]
      ring
  apply congrArg List.prod
  exact List.map_congr_left (fun run hr => single run (allowed run hr))

/-- With geometric fragments, the complete gap depends on the combined continuation. -/
theorem compound_geometric_gap (b r z : ℝ) (hb : b < 1) (hr : r < 1)
    (hz0 : 0 ≤ z) (hz : z < 1) :
    let f := (1-r)*z/(1-r*z)
    (1-b)*f/(1-b*f) = (1-(b+r-b*r))*z/(1-(b+r-b*r)*z) := by
  dsimp
  have h₁ : 1-r*z ≠ 0 := by
    have h := mul_le_mul_of_nonneg_right hr.le hz0
    linarith
  have h₂ : 1-(b+r-b*r)*z ≠ 0 := by
    have hp : b+r-b*r ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hr.le)]
    have h := mul_le_mul_of_nonneg_right hp hz0
    linarith
  have normalize :
      1-b*((1-r)*z/(1-r*z)) = (1-(b+r-b*r)*z)/(1-r*z) := by
    field_simp
    ring
  rw [normalize]
  field_simp
  ring

end FragmentMixture
