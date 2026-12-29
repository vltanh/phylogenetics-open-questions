module

public import RateSaturation.Defs

@[expose] public section

open RateSaturation
open scoped BigOperators

namespace RateSaturation

-- BEGIN TARGET STATEMENTS

private noncomputable def traceMass {H : Type} [DecidableEq H] {n : ℕ}
    (freq : H → ℝ) (stay : ℝ) (emit : Fin (n + 1) → H → ℝ) (path : Fin (n + 1) → H) : ℝ :=
  freq (path 0) * emit 0 (path 0) *
    ∏ i : Fin n, transition freq stay (path i.castSucc) (path i.succ) * emit i.succ (path i.succ)

private theorem sum_snoc {H : Type} [Fintype H] {n : ℕ} (f : (Fin (n + 1) → H) → ℝ) :
    ∑ u, f u = ∑ c : H, ∑ u : Fin n → H, f (Fin.snoc u c) := by
  have h := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => H))
    (fun x : H × (Fin n → H) => f (Fin.snoc x.2 x.1)) f (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h.symm

private theorem traceMass_snoc {H : Type} [DecidableEq H] {n : ℕ}
    (freq : H → ℝ) (stay : ℝ) (emit : Fin (n + 2) → H → ℝ)
    (path : Fin (n + 1) → H) (c : H) :
    traceMass freq stay emit (Fin.snoc path c) =
      traceMass freq stay (fun i => emit i.castSucc) path *
        (transition freq stay (path (Fin.last n)) c * emit (Fin.last (n + 1)) c) := by
  unfold traceMass
  rw [Fin.prod_univ_castSucc]
  have hProd :
      (∏ i : Fin n, transition freq stay
        (Fin.snoc (α := fun _ : Fin (n + 2) => H) path c (i.castSucc.castSucc)) (Fin.snoc (α := fun _ : Fin (n + 2) => H) path c (i.castSucc.succ)) *
          emit i.castSucc.succ (Fin.snoc (α := fun _ : Fin (n + 2) => H) path c (i.castSucc.succ))) =
        ∏ i : Fin n, transition freq stay (path i.castSucc) (path i.succ) *
          emit i.succ.castSucc (path i.succ) := by
    apply Finset.prod_congr rfl
    intro i _
    have hIndex : i.castSucc.succ = i.succ.castSucc := by ext; rfl
    rw [hIndex, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [hProd]
  have hLast : (Fin.last n).succ = Fin.last (n + 1) := by ext; rfl
  have hZero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := by ext; rfl
  rw [hLast, Fin.snoc_last, Fin.snoc_castSucc, hZero, Fin.snoc_castSucc]
  ring

private theorem forward_prefix {H : Type} [Fintype H] {n : ℕ}
    (freq : H → ℝ) (stay : ℝ) (emit : Fin (n + 2) → H → ℝ)
    (j : ℕ) (h : j ≤ n) (c : H) :
    forwardEntry freq stay (fun i : Fin (n + 1) => emit i.castSucc) j c =
      forwardEntry freq stay emit j c := by
  induction j generalizing c with
  | zero =>
    have hZero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := by ext; rfl
    simp [forwardEntry, ← hZero]
  | succ j ih =>
    have hSmall : j < n := by omega
    have hLarge : j < n + 1 := by omega
    simp only [forwardEntry, dif_pos hSmall, dif_pos hLarge, ih (Nat.le_of_lt hSmall)]
    congr 2

private theorem forward_trace_ending {H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (freq : H → ℝ) (stay : ℝ) (emit : Fin (n + 1) → H → ℝ) (c : H) :
    forwardEntry freq stay emit n c =
      ∑ u : Fin n → H, traceMass freq stay emit (Fin.snoc u c) := by
  induction n generalizing c with
  | zero => simp [forwardEntry, traceMass, Fin.snoc_zero]
  | succ n ih =>
    rw [sum_snoc]
    simp only [traceMass_snoc, Fin.snoc_last]
    let prefixEmit : Fin (n + 1) → H → ℝ := fun i => emit i.castSucc
    have hSum (d : H) :
        (∑ u : Fin n → H, traceMass freq stay prefixEmit (Fin.snoc u d)) =
          forwardEntry freq stay emit n d := by
      rw [← ih prefixEmit d]
      exact forward_prefix freq stay emit n le_rfl d
    let prev := forwardEntry freq stay emit n
    let e := emit (Fin.last (n + 1)) c
    have hEnd : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ = Fin.last (n + 1) := by ext; rfl
    rw [forwardEntry, dif_pos (Nat.lt_succ_self n), hEnd]
    change e * (stay * prev c + (1 - stay) * freq c * ∑ d, prev d) = _
    calc
      _ = ∑ d : H, prev d * (transition freq stay d c * e) := by
        have hSplit (d : H) : prev d * (transition freq stay d c * e) =
            (if d = c then stay * prev d else 0) * e + ((1 - stay) * freq c * prev d) * e := by
          by_cases he : d = c <;> simp [transition, he] <;> ring
        simp only [hSplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true]
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [show prev d = _ from (hSum d).symm, Finset.sum_mul]

/-- Theorem 1. Forward likelihood equals the sum over all hidden paths. -/
theorem forward_eq_paths {H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (frequency : H → ℝ) (persistence : ℝ) (emission : Fin (n + 1) → H → ℝ) :
    forwardLikelihood frequency persistence emission =
      pathLikelihood frequency persistence emission := by
  unfold forwardLikelihood pathLikelihood
  rw [sum_snoc]
  apply Finset.sum_congr rfl
  intro c _
  exact forward_trace_ending frequency persistence emission c

private theorem bounded_strict (link : Link) (gamma : ℝ) (cap : 0 ≤ gamma) :
    StrictMonoOn (boundedRate link gamma) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  cases link with
  | rational =>
    have hdx : 0 < 1 + gamma * x := by positivity
    have hdy : 0 < 1 + gamma * y := by positivity
    rw [boundedRate, boundedRate, div_lt_div_iff₀ hdx hdy]
    nlinarith
  | exponential =>
    by_cases h : gamma = 0
    · simpa [boundedRate, h] using hxy
    · have hg := lt_of_le_of_ne cap (Ne.symm h)
      rw [boundedRate, boundedRate, if_neg h, if_neg h, div_lt_div_iff_of_pos_right hg]
      have hh : -gamma * y < -gamma * x := mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hg)
      linarith [Real.exp_lt_exp.mpr hh]

/-- The basic rate-link properties preceding Theorem 1. -/
theorem rate_link_bounds (link : Link) (gamma : ℝ) (positive : 0 < gamma) :
    boundedRate link gamma 0 = 0 ∧ HasDerivAt (boundedRate link gamma) 1 0 ∧
    StrictMonoOn (boundedRate link gamma) (Set.Ici 0) ∧
    Filter.Tendsto (boundedRate link gamma) Filter.atTop (nhds (1 / gamma)) ∧
    (∀ x, 0 ≤ x → boundedRate link 0 x = x) := by
  have hMono := bounded_strict link gamma positive.le
  have hBoundary (x : ℝ) : boundedRate link 0 x = x := by
    cases link <;> simp [boundedRate]
  refine ⟨?_, ?_, hMono, ?_, fun x _ => hBoundary x⟩
  · cases link <;> simp [boundedRate, positive.ne']
  · cases link with
    | rational =>
      have hh := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul gamma)
      have h := (hasDerivAt_id (0 : ℝ)).div hh (by simp)
      change HasDerivAt (fun x : ℝ => x / (1 + gamma * x)) 1 0
      simpa [Pi.div_def, Pi.add_def] using h
    | exponential =>
      have hz := ((hasDerivAt_id (0 : ℝ)).const_mul (-gamma)).exp
      have hh := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hz
      have h := hh.div_const gamma
      have hf : boundedRate .exponential gamma =
          fun x => (1 - Real.exp (-(gamma * x))) / gamma := by
        funext x
        simp [boundedRate, positive.ne']
      rw [hf]
      simpa [positive.ne'] using h
  · cases link with
    | rational =>
      have hi : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
      have hd : Filter.Tendsto (fun x : ℝ => gamma + x⁻¹) Filter.atTop (nhds gamma) := by
        simpa using tendsto_const_nhds.add hi
      have hr : Filter.Tendsto (fun x : ℝ => 1 / (gamma + x⁻¹)) Filter.atTop (nhds (1 / gamma)) :=
        tendsto_const_nhds.div hd positive.ne'
      apply hr.congr'
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hg : 0 < gamma + x⁻¹ := add_pos positive (inv_pos.mpr hx)
      have hden : 0 < 1 + gamma * x := by positivity
      rw [boundedRate]
      field_simp
      ring
    | exponential =>
      have hn : Filter.Tendsto (fun x : ℝ => -gamma * x) Filter.atTop Filter.atBot :=
        (Filter.tendsto_const_mul_atBot_of_neg (neg_neg_of_pos positive)).mpr Filter.tendsto_id
      have he := Real.tendsto_exp_atBot.comp hn
      have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub he
      have hf : boundedRate .exponential gamma =
          fun x => (1 - Real.exp (-(gamma * x))) / gamma := by
        funext x
        simp [boundedRate, positive.ne']
      rw [hf]
      simpa [Function.comp_def] using hh.div_const gamma

theorem rate_contrast_at_infinity (link : Link) (gamma p q : ℝ)
    (cap : 0 < gamma) (hp : 0 < p) (hq : 0 < q) :
    Filter.Tendsto (rateRatio link gamma p q) Filter.atTop (nhds 1) := by
  have hLimit := (rate_link_bounds link gamma cap).2.2.2.1
  have hPos (x : ℝ) (hx : 0 < x) : Filter.Tendsto (fun r : ℝ => x * r) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos hx).mpr Filter.tendsto_id
  have hD := (hLimit.comp (hPos p hp))
  have hN := (hLimit.comp (hPos q hq))
  have hNonzero : (1 / gamma : ℝ) ≠ 0 := div_ne_zero one_ne_zero cap.ne'
  change Filter.Tendsto (fun r => boundedRate link gamma (q * r) / boundedRate link gamma (p * r)) Filter.atTop (nhds 1)
  simpa only [Function.comp_def, Pi.div_def, div_self hNonzero] using hN.div hD hNonzero

theorem rate_contrast_below_product (link : Link) (gamma p q r : ℝ)
    (cap : 0 < gamma) (hp : 0 < p) (hOrder : p < q) (hr : 0 < r) :
    rateRatio link gamma p q r < q / p := by
  have hq := hp.trans hOrder
  have hxp : 0 < p * r := mul_pos hp hr
  have hxq : 0 < q * r := mul_pos hq hr
  have ha : 0 < gamma * (p * r) := mul_pos cap hxp
  have hb : 0 < gamma * (q * r) := mul_pos cap hxq
  have hN : 0 < boundedRate link gamma (p * r) := by
    rw [← (rate_link_bounds link gamma cap).1]
    exact bounded_strict link gamma cap.le le_rfl hxp.le hxp
  rw [rateRatio, div_lt_div_iff₀ hN hp]
  cases link with
  | rational =>
    have hpDen : 0 < 1 + gamma * (p * r) := by positivity
    have hqDen : 0 < 1 + gamma * (q * r) := by positivity
    have hNum : 0 < q * (p * r) := mul_pos hq hxp
    have hlt : 1 + gamma * (p * r) < 1 + gamma * (q * r) := by
      linarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hOrder hr) cap]
    have h := div_lt_div_of_pos_left hNum hpDen hlt
    convert h using 1 <;> simp only [boundedRate] <;> ring
  | exponential =>
    let t := p / q
    have ht : 0 < t := div_pos hp hq
    have ht' : 0 < 1 - t := sub_pos.mpr ((div_lt_one hq).mpr hOrder)
    have he := strictConvexOn_exp.2 (Set.mem_univ (-gamma * (q * r)))
      (Set.mem_univ (0 : ℝ)) (show -gamma * (q * r) ≠ 0 by rw [neg_mul]; linarith)
      ht ht' (by ring : t + (1 - t) = 1)
    have hArg : t * (-gamma * (q * r)) + (1 - t) * 0 = -gamma * (p * r) := by
      dsimp [t]
      field_simp
      ring
    simp only [smul_eq_mul, hArg, Real.exp_zero] at he
    have hMult := mul_lt_mul_of_pos_left he hq
    have hqt : q * t = p := by dsimp [t]; field_simp
    have hLt : (1 - Real.exp (-gamma * (q * r))) * p <
        q * (1 - Real.exp (-gamma * (p * r))) := by
      nlinarith [hMult, congrArg (fun x => x * Real.exp (-gamma * (q * r))) hqt]
    convert div_lt_div_of_pos_right hLt cap using 1 <;>
      simp only [boundedRate, if_neg cap.ne'] <;> ring


/-- Equation (JC). The tree mismatch transformation is inverted by its logarithm. -/
theorem mismatch_inverse (distance rate : ℝ) (calibrated : 0 < distance) :
    fromMismatch distance (mismatch distance rate) = rate := by
  have harg : 1 - 4 * mismatch distance rate / 3 = Real.exp (-4 * distance * rate / 3) := by
    unfold mismatch
    ring
  rw [fromMismatch, harg, Real.log_exp]
  field_simp
private theorem jc_strict (distance : ℝ) (positive : 0 < distance) :
    StrictMono (mismatch distance) := by
  intro x y h
  have hStep : -4 * distance * y / 3 < -4 * distance * x / 3 := by
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact mul_lt_mul_of_neg_left h (by linarith)
  unfold mismatch
  linarith [Real.exp_lt_exp.mpr hStep]

theorem rational_doubled (gamma x : ℝ) (cap : 0 ≤ gamma) (hx : 0 ≤ x) :
    boundedRate .rational gamma (2 * x) =
      2 * boundedRate .rational gamma x / (1 + gamma * boundedRate .rational gamma x) := by
  have hd : 0 < 1 + gamma * x := by positivity
  have hd' : 0 < 1 + gamma * (2 * x) := by positivity
  have hv : 0 ≤ boundedRate .rational gamma x := div_nonneg hx hd.le
  have he : 0 < 1 + gamma * boundedRate .rational gamma x := by positivity
  rw [eq_div_iff he.ne']
  simp only [boundedRate]
  field_simp
  ring

theorem exponential_doubled (gamma x : ℝ) :
    boundedRate .exponential gamma (2 * x) =
      2 * boundedRate .exponential gamma x - gamma * (boundedRate .exponential gamma x)^2 := by
  by_cases hg : gamma = 0
  · simp [boundedRate, hg]
  · have he : Real.exp (-gamma * (2 * x)) = (Real.exp (-gamma * x))^2 := by
      rw [show -gamma * (2 * x) = (-gamma * x) + (-gamma * x) by ring, Real.exp_add, pow_two]
    simp only [boundedRate, if_neg hg, he]
    field_simp
    ring

theorem doubled_links_identify_boundary (gammaR gammaE a b : ℝ)
    (hR : 0 ≤ gammaR) (ha : 0 < a) (hab : a < b)
    (hA : 2 * a / (1 + gammaR * a) = 2 * a - gammaE * a^2)
    (hB : 2 * b / (1 + gammaR * b) = 2 * b - gammaE * b^2) :
    gammaR = 0 ∧ gammaE = 0 := by
  have hb : 0 < b := ha.trans hab
  have hEq (v : ℝ) (hv : 0 < v)
      (h : 2 * v / (1 + gammaR * v) = 2 * v - gammaE * v^2) :
      gammaE * (1 + gammaR * v) = 2 * gammaR := by
    have hd : 0 < 1 + gammaR * v := by positivity
    rw [div_eq_iff hd.ne'] at h
    apply (mul_left_cancel₀ (pow_ne_zero 2 hv.ne'))
    nlinarith
  have h1 := hEq a ha hA
  have h2 := hEq b hb hB
  have hz : gammaE * gammaR * (b - a) = 0 := by nlinarith
  have hd : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have h0 : gammaE * gammaR = 0 := (mul_eq_zero.mp hz).resolve_right hd
  rcases mul_eq_zero.mp h0 with h | h
  · simp [h] at h1
    exact ⟨by linarith, h⟩
  · simp [h] at h1
    exact ⟨h, h1⟩

private theorem sum_triple_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ y, f y = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) := {
    toFun t := ![t.1, t.2.1, t.2.2]
    invFun y := (y 0, y 1, y 2)
    left_inv := by rintro ⟨a, b, c⟩; rfl
    right_inv := by intro y; funext i; fin_cases i <;> rfl
  }
  have h := Fintype.sum_equiv e (fun t => f ![t.1, t.2.1, t.2.2]) f (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h.symm

private noncomputable def stationaryTriple (pi theta u0 u1 : ℝ) (y : Fin 3 → Bool) : ℝ :=
  let freq := fun c : Bool => if c then pi else 1 - pi
  let emit := fun c : Bool => observed (if c then u1 else u0)
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    (freq a * emit a (y 0)) *
      ((transition freq theta a b * emit b (y 1)) *
        (transition freq theta b c * emit c (y 2)))

private def symbolicMoments (pi theta u0 u1 : ℝ) : TripleMoments :=
  ⟨u0 + pi * (u1 - u0), pi * (1 - pi) * (u1 - u0)^2 * theta,
    pi * (1 - pi) * (u1 - u0)^2 * theta^2,
    pi * (1 - pi) * (1 - 2 * pi) * (u1 - u0)^3 * theta^2⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private theorem exact_triple_moments (pi theta u0 u1 : ℝ) :
    moments (stationaryTriple pi theta u0 u1) = symbolicMoments pi theta u0 u1 := by
  let law := stationaryTriple pi theta u0 u1
  have hmean : ∑ y : Fin 3 → Bool, bit (y 0) * law y = u0 + pi * (u1 - u0) := by
    simp only [law, stationaryTriple, sum_triple_bool, Fintype.sum_bool]
    simp [bit, observed, transition]
    ring
  change moments law = _
  unfold moments symbolicMoments
  rw [hmean]
  congr 1 <;>
    simp only [law, stationaryTriple, sum_triple_bool, Fintype.sum_bool] <;> simp [bit, observed, transition] <;> ring <;> trivial

theorem phase_moment_identities (link : Link) (m : Model) (distance phase : ℝ)
    (period : ℕ) :
    let theta := m.persistence ^ period
    let u0 := mismatch distance (boundedRate link m.gamma (phase * m.slow))
    let u1 := mismatch distance (boundedRate link m.gamma (phase * m.fast))
    moments (phaseLaw link m distance phase period) =
      ⟨u0 + m.highMass * (u1 - u0), m.highMass * (1 - m.highMass) * (u1 - u0)^2 * theta,
        m.highMass * (1 - m.highMass) * (u1 - u0)^2 * theta^2,
        m.highMass * (1 - m.highMass) * (1 - 2 * m.highMass) * (u1 - u0)^3 * theta^2⟩ := by
  dsimp only
  have hLaw : phaseLaw link m distance phase period =
      stationaryTriple m.highMass (m.persistence ^ period)
        (mismatch distance (boundedRate link m.gamma (phase * m.slow)))
        (mismatch distance (boundedRate link m.gamma (phase * m.fast))) := by
    funext y
    unfold phaseLaw pathLikelihood stationaryTriple
    rw [sum_triple_bool]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [Fin.prod_univ_two]
    cases a <;> cases b <;> cases c <;> rfl
  rw [hLaw, exact_triple_moments]
  rfl

/-- Theorem 2. Explicit inversion of the three-observation phase law. -/
theorem phase_inversion (link : Link) (m : Model) (valid : m.valid)
    (distance phase : ℝ) (calibrated : 0 < distance) (positive : 0 < phase)
    (period : ℕ) (nonzero : 0 < period) :
    decodePhase (moments (phaseLaw link m distance phase period)) period distance =
      (m.highMass, m.persistence, boundedRate link m.gamma (phase * m.slow),
        boundedRate link m.gamma (phase * m.fast)) := by
  obtain ⟨hπ, hπ₁, hStay, hStay1, hSlow, hOrder, hCap⟩ := valid
  let pi := m.highMass
  let theta := m.persistence ^ period
  let v0 := boundedRate link m.gamma (phase * m.slow)
  let v1 := boundedRate link m.gamma (phase * m.fast)
  let u0 := mismatch distance v0
  let u1 := mismatch distance v1
  let gap := u1 - u0
  let variance := pi * (1 - pi) * gap^2
  have hTheta : 0 < theta := pow_pos hStay _
  have hDiff : 0 < gap := by
    have hPos0 : 0 ≤ phase * m.slow := mul_nonneg positive.le hSlow
    have hPos1 : 0 ≤ phase * m.fast := mul_nonneg positive.le (hSlow.trans hOrder.le)
    have hIncreasing := bounded_strict link m.gamma hCap
    have hRates : v0 < v1 := hIncreasing hPos0 hPos1 (mul_lt_mul_of_pos_left hOrder positive)
    exact sub_pos.mpr (jc_strict distance calibrated hRates)
  have hVariance : 0 < variance := by
    have hpos : 0 < (1 - pi) := sub_pos.mpr hπ₁
    exact mul_pos (mul_pos hπ hpos) (pow_pos hDiff _)
  have hPower : Real.rpow theta (1 / (period : ℝ)) = m.persistence := by
    have hp : (period : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt nonzero)
    change (m.persistence ^ period) ^ (1 / (period : ℝ)) = _
    rw [← Real.rpow_natCast_mul hStay.le,
      show (period : ℝ) * (1 / (period : ℝ)) = 1 by field_simp, Real.rpow_one]
  have hT : variance * theta^2 / (variance * theta) = theta := by field_simp
  have hV : variance * theta / theta = variance := by field_simp
  have hB : (pi * (1 - pi) * (1 - 2*pi) * gap^3 * theta^2) / (theta^2 * variance) =
      (1 - 2*pi) * gap := by
    field_simp [hTheta.ne', hVariance.ne']
    dsimp [variance]
    ring
  have hS : ((1 - 2*pi) * gap)^2 + 4 * variance = gap^2 := by
    dsimp [variance]
    ring
  have hPi : (1 - ((1 - 2*pi) * gap) / gap) / 2 = pi := by field_simp; ring
  rw [phase_moment_identities]
  change decodePhase
    ⟨u0 + pi * gap, variance * theta, variance * theta^2, pi * (1 - pi) * (1 - 2*pi) * gap^3 * theta^2⟩
    period distance = (pi, m.persistence, v0, v1)
  simp only [decodePhase]
  rw [hT, hV, hB, hS, Real.sqrt_sq hDiff.le, hPi, hPower,
    show u0 + pi * gap - pi * gap = u0 by ring,
    show u0 + gap = u1 by dsimp [gap]; ring]
  rw [show u0 = mismatch distance v0 from rfl, show u1 = mismatch distance v1 from rfl,
    mismatch_inverse distance v0 calibrated, mismatch_inverse distance v1 calibrated]

/-- Theorem 2. Two multipliers determine the rational cap. -/
theorem rational_cap_recovery (p q r gamma : ℝ)
    (positive : 0 < p) (distinct : p < q) (rate : 0 < r) (cap : 0 ≤ gamma) :
    rationalCap p q (boundedRate .rational gamma (p * r))
      (boundedRate .rational gamma (q * r)) = gamma := by
  have hq : 0 < q := positive.trans distinct
  have hpR : 0 < p * r := mul_pos positive rate
  have hqR : 0 < q * r := mul_pos hq rate
  have hpD : 0 < 1 + gamma * (p * r) := by positivity
  have hqD : 0 < 1 + gamma * (q * r) := by positivity
  have hqp : q - p ≠ 0 := ne_of_gt (sub_pos.mpr distinct)
  unfold rationalCap boundedRate
  field_simp
  ring
private theorem equal_phase_rates (link : Link) (m₁ m₂ : Model)
    (valid₁ : m₁.valid) (valid₂ : m₂.valid) (distance phase : ℝ)
    (calibrated : 0 < distance) (phasePos : 0 < phase) (period : ℕ) (nonzero : 0 < period)
    (law : phaseLaw link m₁ distance phase period = phaseLaw link m₂ distance phase period) :
    m₁.highMass = m₂.highMass ∧ m₁.persistence = m₂.persistence ∧
      boundedRate link m₁.gamma (phase * m₁.slow) = boundedRate link m₂.gamma (phase * m₂.slow) ∧
      boundedRate link m₁.gamma (phase * m₁.fast) = boundedRate link m₂.gamma (phase * m₂.fast) := by
  have h := congrArg (fun data => decodePhase (moments data) period distance) law
  rw [phase_inversion link m₁ valid₁ distance phase calibrated phasePos period nonzero,
    phase_inversion link m₂ valid₂ distance phase calibrated phasePos period nonzero] at h
  simpa using h

private theorem rate_argument_injective (link : Link) (p gamma a b : ℝ)
    (hp : 0 < p) (hg : 0 ≤ gamma) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    boundedRate link gamma (p * a) = boundedRate link gamma (p * b) → a = b := by
  intro h
  have hEq := (bounded_strict link gamma hg).injOn (mul_nonneg hp.le ha) (mul_nonneg hp.le hb) h
  exact mul_left_cancel₀ hp.ne' hEq

theorem rational_two_phase_recovery (m₁ m₂ : Model)
    (valid₁ : m₁.valid) (valid₂ : m₂.valid)
    (distance p q : ℝ) (calibrated : 0 < distance) (positive : 0 < p) (distinct : p < q)
    (period : ℕ) (nonzero : 0 < period)
    (pLaw : phaseLaw .rational m₁ distance p period = phaseLaw .rational m₂ distance p period)
    (qLaw : phaseLaw .rational m₁ distance q period = phaseLaw .rational m₂ distance q period) :
    m₁ = m₂ := by
  obtain ⟨hMass, hStay, hSlow, hFast⟩ :=
    equal_phase_rates .rational m₁ m₂ valid₁ valid₂ distance p calibrated positive period nonzero pLaw
  obtain ⟨_, _, _, hFast'⟩ :=
    equal_phase_rates .rational m₁ m₂ valid₁ valid₂ distance q calibrated (positive.trans distinct) period nonzero qLaw
  obtain ⟨_, _, _, _, h0, h1, hg⟩ := valid₁
  obtain ⟨_, _, _, _, h0', h1', hg'⟩ := valid₂
  have hGamma : m₁.gamma = m₂.gamma := by
    rw [← rational_cap_recovery p q m₁.fast m₁.gamma positive distinct (h0.trans_lt h1) hg,
      ← rational_cap_recovery p q m₂.fast m₂.gamma positive distinct (h0'.trans_lt h1') hg',
      hFast, hFast']
  have hSameSlow := rate_argument_injective .rational p m₂.gamma m₁.slow m₂.slow positive hg' h0 h0'
    (by simpa only [hGamma] using hSlow)
  have hSameFast := rate_argument_injective .rational p m₂.gamma m₁.fast m₂.fast positive hg'
    (h0.trans h1.le) (h0'.trans h1'.le) (by simpa only [hGamma] using hFast)
  cases m₁
  cases m₂
  simp_all

theorem rational_product_separation (m productModel : Model)
    (hm : m.valid) (hp : productModel.valid) (cap : 0 < m.gamma) (product : productModel.gamma = 0)
    (distance p q : ℝ) (calibrated : 0 < distance) (positive : 0 < p) (distinct : p < q)
    (period : ℕ) (nonzero : 0 < period)
    (pLaw : phaseLaw .rational m distance p period = phaseLaw .rational productModel distance p period) :
    phaseLaw .rational m distance q period ≠ phaseLaw .rational productModel distance q period := by
  intro he
  have h := rational_two_phase_recovery m productModel hm hp distance p q calibrated positive
    distinct period nonzero pLaw he
  rw [h, product] at cap
  exact (lt_irrefl _ cap)

private theorem inverse_at_effective (link : Link) (p gamma v : ℝ) (hp : 0 < p)
    (hg : 0 ≤ gamma) (hv : 0 ≤ v) (hBelow : gamma * v < 1) :
    0 ≤ inverseRegional link p gamma v ∧
      boundedRate link gamma (p * inverseRegional link p gamma v) = v := by
  have basePos : 0 < 1 - gamma * v := by linarith
  cases link with
  | rational =>
    have hden := mul_pos hp basePos
    have hx : 0 ≤ p * (v / (p * (1 - gamma * v))) :=
      mul_nonneg hp.le (div_nonneg hv hden.le)
    refine ⟨div_nonneg hv hden.le, ?_⟩
    have hR : 0 < 1 + gamma * (p * (v / (p * (1 - gamma * v)))) := by positivity
    simp only [boundedRate, inverseRegional]
    rw [div_eq_iff hR.ne']
    have hc : p * (v / (p * (1 - gamma * v))) = v / (1 - gamma * v) := by
      field_simp [hp.ne', basePos.ne']
    rw [hc]
    have hbase' : 1 - v * gamma ≠ 0 := by simpa [mul_comm] using basePos.ne'
    field_simp [basePos.ne', hbase'] <;> ring <;> field_simp [hbase'] <;> ring
  | exponential =>
    by_cases hzero : gamma = 0
    · simp [inverseRegional, boundedRate, hzero, div_nonneg hv hp.le]
      field_simp
    · have hg' : 0 < gamma := lt_of_le_of_ne hg (Ne.symm hzero)
      have hLog : Real.log (1 - gamma * v) ≤ 0 := Real.log_nonpos basePos.le
        (by nlinarith [mul_nonneg hg hv])
      refine ⟨?_, ?_⟩
      · simp [inverseRegional, hzero, div_nonneg (neg_nonneg.mpr hLog) (mul_pos hg' hp).le]
      · simp only [inverseRegional, boundedRate, if_neg hzero]
        have hMul : -gamma * (p * (-Real.log (1 - gamma * v) / (gamma * p))) =
            Real.log (1 - gamma * v) := by
          field_simp <;> ring
        rw [hMul, Real.exp_log basePos]
        field_simp <;> ring

/-- Theorem 2. One multiplier leaves a continuum of equivalent cap parameters. -/
theorem constant_design_ambiguity (link : Link) (m : Model) (valid : m.valid)
    (distance p gamma : ℝ) (calibrated : 0 < distance) (positive : 0 < p)
    (cap : 0 ≤ gamma) (below : gamma * boundedRate link m.gamma (p * m.fast) < 1) :
    ∃ m' : Model, m'.valid ∧ m'.gamma = gamma ∧ m'.highMass = m.highMass ∧
      m'.persistence = m.persistence ∧
      m'.slow = inverseRegional link p gamma (boundedRate link m.gamma (p * m.slow)) ∧
      m'.fast = inverseRegional link p gamma (boundedRate link m.gamma (p * m.fast)) ∧
      ∀ n : ℕ, constantLaw (n := n) link m' distance p = constantLaw (n := n) link m distance p := by
  obtain ⟨hMass, hMass1, hStay, hStay1, hSlow, hRates, hModelCap⟩ := valid
  let v0 := boundedRate link m.gamma (p * m.slow)
  let v1 := boundedRate link m.gamma (p * m.fast)
  have hMono := bounded_strict link m.gamma hModelCap
  have hZero : boundedRate link m.gamma 0 = 0 := by
    rcases eq_or_lt_of_le hModelCap with h | h
    · cases link <;> simp [boundedRate, ← h]
    · exact (rate_link_bounds link m.gamma h).1
  have h0 : 0 ≤ v0 := by
    rw [← hZero]
    exact hMono.monotoneOn le_rfl (mul_nonneg positive.le hSlow) (mul_nonneg positive.le hSlow)
  have h01 : v0 < v1 := hMono (mul_nonneg positive.le hSlow)
    (mul_nonneg positive.le (hSlow.trans hRates.le)) (mul_lt_mul_of_pos_left hRates positive)
  have hBelow0 : gamma * v0 < 1 :=
    (mul_le_mul_of_nonneg_left h01.le cap).trans_lt below
  obtain ⟨hs, hsEq⟩ := inverse_at_effective link p gamma v0 positive cap h0 hBelow0
  obtain ⟨hf, hfEq⟩ := inverse_at_effective link p gamma v1 positive cap (h0.trans h01.le) below
  have hOrder : inverseRegional link p gamma v0 < inverseRegional link p gamma v1 := by
    by_contra hn
    have hh := (bounded_strict link gamma cap).monotoneOn (mul_nonneg positive.le hf)
      (mul_nonneg positive.le hs) (mul_le_mul_of_nonneg_left (not_lt.mp hn) positive.le)
    rw [hsEq, hfEq] at hh
    exact not_le_of_gt h01 hh
  let m' : Model := ⟨m.highMass, m.persistence, inverseRegional link p gamma v0,
    inverseRegional link p gamma v1, gamma⟩
  refine ⟨m', ⟨hMass, hMass1, hStay, hStay1, hs, hOrder, cap⟩, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro n
  funext y
  unfold constantLaw
  have hEmit (c : Bool) :
      boundedRate link m'.gamma (p * m'.rate c) =
        boundedRate link m.gamma (p * m.rate c) := by
    cases c
    · exact hsEq
    · exact hfEq
  have hFreq : m'.freq = m.freq := rfl
  rw [hFreq, show m'.persistence = m.persistence from rfl]
  simp_rw [hEmit]

/-- The scale identity following Theorem 2. -/
theorem calibration_scaling (link : Link) (distance gamma x : ℝ)
    (nonzero : 0 < distance) :
    distance * boundedRate link gamma x = boundedRate link (gamma / distance) (distance * x) := by
  have hScale : gamma / distance * (distance * x) = gamma * x := by
    field_simp
  have hNeg : -(gamma / distance) * (distance * x) = -gamma * x := by
    rw [neg_mul, hScale, neg_mul]
  cases link with
  | rational =>
    simp only [boundedRate, hScale]
    ring
  | exponential =>
    by_cases hZero : gamma = 0
    · simp [boundedRate, hZero]
    · have hDiv : gamma / distance ≠ 0 := div_ne_zero hZero nonzero.ne'
      simp only [boundedRate, if_neg hZero, if_neg hDiv, hNeg]
      field_simp
theorem doubled_phase_links_identify_product (rModel eModel : Model)
    (rValid : rModel.valid) (eValid : eModel.valid) (twoPositive : 0 < rModel.slow)
    (distance p : ℝ) (calibrated : 0 < distance) (positive : 0 < p)
    (period : ℕ) (nonzero : 0 < period)
    (pLaw : phaseLaw .rational rModel distance p period = phaseLaw .exponential eModel distance p period)
    (qLaw : phaseLaw .rational rModel distance (2 * p) period =
      phaseLaw .exponential eModel distance (2 * p) period) :
    rModel.gamma = 0 ∧ eModel.gamma = 0 := by
  have recover (phase : ℝ) (hp : 0 < phase)
      (same : phaseLaw .rational rModel distance phase period =
        phaseLaw .exponential eModel distance phase period) :
      boundedRate .rational rModel.gamma (phase * rModel.slow) =
        boundedRate .exponential eModel.gamma (phase * eModel.slow) ∧
      boundedRate .rational rModel.gamma (phase * rModel.fast) =
        boundedRate .exponential eModel.gamma (phase * eModel.fast) := by
    have h := congrArg (fun law => decodePhase (moments law) period distance) same
    rw [phase_inversion .rational rModel rValid distance phase calibrated hp period nonzero,
      phase_inversion .exponential eModel eValid distance phase calibrated hp period nonzero] at h
    have hs := congrArg (fun t : ℝ × ℝ × ℝ × ℝ => t.2.2.1) h
    have hf := congrArg (fun t : ℝ × ℝ × ℝ × ℝ => t.2.2.2) h
    exact ⟨hs, hf⟩
  obtain ⟨hP0, hP1⟩ := recover p positive pLaw
  obtain ⟨hQ0, hQ1⟩ := recover (2 * p) (by positivity) qLaw
  obtain ⟨_, _, _, _, hs, ho, hg⟩ := rValid
  let v (r : ℝ) := boundedRate .rational rModel.gamma (p * r)
  have hPos : 0 < v rModel.slow := by
    have hNum := mul_pos positive twoPositive
    have hDen : 0 < 1 + rModel.gamma * (p * rModel.slow) := by positivity
    exact div_pos hNum hDen
  have hOrder : v rModel.slow < v rModel.fast :=
    bounded_strict .rational rModel.gamma hg (mul_nonneg positive.le hs)
      (mul_nonneg positive.le (hs.trans ho.le)) (mul_lt_mul_of_pos_left ho positive)
  have hRel (s t : ℝ) (hs : 0 ≤ s)
      (hP : v s = boundedRate .exponential eModel.gamma (p * t))
      (hQ : boundedRate .rational rModel.gamma ((2 * p) * s) =
        boundedRate .exponential eModel.gamma ((2 * p) * t)) :
      2 * v s / (1 + rModel.gamma * v s) = 2 * v s - eModel.gamma * (v s)^2 := by
    rw [show (2 * p) * s = 2 * (p * s) by ring, show (2 * p) * t = 2 * (p * t) by ring,
      rational_doubled rModel.gamma (p * s) hg (mul_nonneg positive.le hs),
      exponential_doubled eModel.gamma (p * t), ← hP] at hQ
    exact hQ
  exact doubled_links_identify_boundary _ _ _ _ hg hPos hOrder
    (hRel rModel.slow eModel.slow hs hP0 hQ0)
    (hRel rModel.fast eModel.fast (hs.trans ho.le) hP1 hQ1)

-- END TARGET STATEMENTS

end RateSaturation
