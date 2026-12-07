module

public import AnnotatedSeeds.Model

@[expose] public section

open scoped BigOperators

namespace AnnotatedSeedsChallenge

open AnnotatedSeeds

variable {H R K : Type*}

private theorem logTerm_eq_mul (x y : ℝ) :
    logTerm x y = x * Real.log (x / y) := by
  by_cases hx : x = 0 <;> simp [logTerm, hx]

private theorem logTerm_scale (x y : ℝ) :
    logTerm (x * y) y = (x * y) * Real.log x := by
  rw [logTerm_eq_mul]
  by_cases hy : y = 0
  · simp [hy]
  · rw [mul_div_cancel_right₀ _ hy]

private theorem law_posterior [Fintype H] [Nonempty H] (w : H → ℝ)
    (hw : ∀ h, 0 < w h) :
    isLaw (posterior w) ∧ (∀ h, 0 < posterior w h) := by
  have htotal : 0 < total w :=
    Finset.sum_pos (fun h _ => hw h) Finset.univ_nonempty
  have hpost (h : H) : 0 < posterior w h := div_pos (hw h) htotal
  refine ⟨⟨fun h => (hpost h).le, ?_⟩, hpost⟩
  change (∑ h, w h / total w) = 1
  rw [← Finset.sum_div]
  exact div_self htotal.ne'

private theorem law_tilted [DecidableEq H] [Fintype H] (p : H → ℝ) (hp : isLaw p)
    (C : Finset H) (hm : 0 < eventMass p C) (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1) :
    isLaw (tilted p C η) := by
  refine ⟨fun i => ?_, ?_⟩
  · have hbase := mul_nonneg (sub_nonneg.mpr hη.2) (hp.1 i)
    unfold tilted
    split
    · exact add_nonneg hbase (div_nonneg (mul_nonneg hη.1 (hp.1 i)) hm.le)
    · exact add_nonneg hbase le_rfl
  · unfold isLaw at hp
    unfold total tilted
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum : (∑ h, if h ∈ C then η * p h / eventMass p C else 0) = η := by
      rw [Finset.sum_ite_mem, ← Finset.sum_div, ← Finset.mul_sum, Finset.univ_inter, ← eventMass]
      exact mul_div_cancel_right₀ _ hm.ne'
    rw [hsum]
    change (1 - η) * total p + η = 1
    rw [hp.2]
    ring

theorem relativeEntropy_nonnegative [Fintype H] (p q : H → ℝ)
    (hp : isLaw p) (hq : isLaw q) (hpos : ∀ h, 0 < q h) :
    0 ≤ relativeEntropy p q := by
  have point (h : H) : p h - q h ≤ logTerm (p h) (q h) := by
    by_cases hx : p h = 0
    · simp [logTerm, hx, (hpos h).le]
    · have hph := lt_of_le_of_ne (hp.1 h) (Ne.symm hx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hpos h) hph)
      have hmul := mul_le_mul_of_nonneg_left hlog (hp.1 h)
      have hqmul : p h * (q h / p h - 1) = q h - p h := by
        field_simp
      rw [hqmul, Real.log_div (hpos h).ne' hph.ne'] at hmul
      rw [logTerm_eq_mul, Real.log_div hph.ne' (hpos h).ne']
      linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun h _ => point h)
  rw [Finset.sum_sub_distrib] at hs
  change total p - total q ≤ relativeEntropy p q at hs
  rw [hp.2, hq.2, sub_self] at hs
  exact hs

theorem variational_identity [Fintype H] [Nonempty H] (w u Q : H → ℝ)
    (hw : ∀ h, 0 < w h) (hu : ∀ h, 0 < u h) (hQ : isLaw Q) :
    Real.log (total u / total w) =
      expectedLogRatio Q w u - relativeEntropy Q (posterior w) +
        relativeEntropy Q (posterior u) := by
  have htw : 0 < total w := Finset.sum_pos (fun h _ => hw h) Finset.univ_nonempty
  have htu : 0 < total u := Finset.sum_pos (fun h _ => hu h) Finset.univ_nonempty
  have hpostw := (law_posterior w hw).2
  have hpostu := (law_posterior u hu).2
  calc
    Real.log (total u / total w) =
        ∑ h, Q h * Real.log (total u / total w) := by
      rw [← Finset.sum_mul]
      change Real.log (total u / total w) = total Q * _
      rw [hQ.2, one_mul]
    _ = ∑ h, (Q h * Real.log (u h / w h) -
        logTerm (Q h) (posterior w h) + logTerm (Q h) (posterior u h)) := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hx : Q h = 0
      · simp [hx, logTerm]
      · simp only [logTerm_eq_mul]
        rw [Real.log_div htu.ne' htw.ne', Real.log_div (hu h).ne' (hw h).ne',
          Real.log_div hx (hpostw h).ne', Real.log_div hx (hpostu h).ne']
        unfold posterior
        rw [Real.log_div (hw h).ne' htw.ne', Real.log_div (hu h).ne' htu.ne']
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rfl

theorem event_entropy [DecidableEq H] [Fintype H]
    (p : H → ℝ) (hp : isLaw p) (_hpos : ∀ h, 0 < p h)
    (C : Finset H) (hm : 0 < eventMass p C) (η : ℝ) (_hη : 0 ≤ η ∧ η ≤ 1) :
    relativeEntropy (tilted p C η) p =
      binaryEntropy (eventMass p C + η * (1 - eventMass p C)) (eventMass p C) := by
  let γ := eventMass p C
  let a := γ + η * (1 - γ)
  let f := 1 - η + η / γ
  let g := 1 - η
  have hγ : 0 < γ := hm
  have hγc : (∑ h ∈ Cᶜ, p h) = 1 - γ := by
    have h := Finset.sum_add_sum_compl C p
    change γ + (∑ h ∈ Cᶜ, p h) = total p at h
    rw [hp.2] at h
    linarith
  have ha : a = f * γ := by
    dsimp [a, f]
    field_simp
    ring
  have hc : 1 - a = g * (1 - γ) := by dsimp [a, g]; ring
  have onEvent (h : H) (hh : h ∈ C) :
      logTerm (tilted p C η h) (p h) = (f * p h) * Real.log f := by
    have hmul : tilted p C η h = f * p h := by
      simp only [tilted, ite_eq_left hh, f, γ]
      ring
    rw [hmul, logTerm_scale]
  have offEvent (h : H) (hh : h ∈ Cᶜ) :
      logTerm (tilted p C η h) (p h) = (g * p h) * Real.log g := by
    have hn := Finset.mem_compl.mp hh
    simp only [tilted, ite_eq_right hn, add_zero, g, logTerm_scale]
  change relativeEntropy (tilted p C η) p = binaryEntropy a γ
  unfold relativeEntropy binaryEntropy
  rw [← Finset.sum_add_sum_compl C (fun h => logTerm (tilted p C η h) (p h)),
    Finset.sum_congr rfl onEvent, Finset.sum_congr rfl offEvent]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hγc]
  change f * γ * Real.log f + g * (1 - γ) * Real.log g =
    logTerm a γ + logTerm (1 - a) (1 - γ)
  rw [hc, ha, logTerm_scale, logTerm_scale]

private theorem parameterMass_pos [Fintype R] [Fintype K]
    (row : R → K → ℝ) (hr : ∀ r k, 0 < row r k) (times : H → R → K → ℕ) (h : H) :
    0 < parameterMass row times h :=
  Finset.prod_pos fun r _ => Finset.prod_pos fun k _ => pow_pos (hr r k) _

theorem count_expansion [Fintype H] [Fintype R] [Fintype K]
    (p q : R → K → ℝ) (hp : ∀ r k, 0 < p r k) (hq : ∀ r k, 0 < q r k)
    (Q : H → ℝ) (times : H → R → K → ℕ) :
    expectedLogRatio Q (parameterMass p times) (parameterMass q times) =
      ∑ r, ∑ k, expectedUses Q times r k * Real.log (q r k / p r k) := by
  have logMass (row : R → K → ℝ) (hr : ∀ r k, 0 < row r k) (h : H) :
      Real.log (parameterMass row times h) = ∑ r, ∑ k, (times h r k : ℝ) * Real.log (row r k) := by
    unfold parameterMass
    rw [Real.log_prod (fun r _ => Finset.prod_ne_zero_iff.mpr
      (fun k _ => pow_ne_zero _ (hr r k).ne'))]
    apply Finset.sum_congr rfl
    intro r _
    rw [Real.log_prod (fun k _ => pow_ne_zero _ (hr r k).ne')]
    simp only [Real.log_pow]
  have logRatio (h : H) :
      Real.log (parameterMass q times h / parameterMass p times h) =
        ∑ r, ∑ k, (times h r k : ℝ) * Real.log (q r k / p r k) := by
    rw [Real.log_div (parameterMass_pos q hq times h).ne' (parameterMass_pos p hp times h).ne',
      logMass q hq, logMass p hp,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.log_div (hq r k).ne' (hp r k).ne', mul_sub]
  simp only [expectedLogRatio, logRatio, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [expectedUses, Finset.sum_mul, mul_assoc]

theorem certificate [DecidableEq H] [Fintype H] [Nonempty H]
    (w u : H → ℝ) (hw : ∀ h, 0 < w h) (hu : ∀ h, 0 < u h)
    (C : Finset H) (hC : 0 < eventMass (posterior w) C)
    (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1) :
    expectedLogRatio (tilted (posterior w) C η) w u -
      binaryEntropy (eventMass (posterior w) C + η * (1 - eventMass (posterior w) C))
        (eventMass (posterior w) C) ≤ Real.log (total u / total w) := by
  have ⟨hwp, hwp'⟩ := law_posterior w hw
  have ⟨hup, hup'⟩ := law_posterior u hu
  have hTilt := law_tilted (posterior w) hwp C hC η hη
  have hi := variational_identity w u _ hw hu hTilt
  rw [event_entropy (posterior w) hwp hwp' C hC η hη] at hi
  have hnonneg := relativeEntropy_nonnegative _ _ hTilt hup hup'
  linarith

theorem dataset_certificate {I : Type*} [Fintype I] (Paths : I → Type*)
    [∀ i, Fintype (Paths i)] [∀ i, Nonempty (Paths i)] [∀ i, DecidableEq (Paths i)]
    (w u : (i : I) → Paths i → ℝ) (C : (i : I) → Finset (Paths i)) (η : I → ℝ)
    (hw : ∀ i h, 0 < w i h) (hu : ∀ i h, 0 < u i h)
    (hC : ∀ i, 0 < eventMass (posterior (w i)) (C i))
    (hη : ∀ i, 0 ≤ η i ∧ η i ≤ 1) :
    (∑ i, let p := posterior (w i)
          let γ := eventMass p (C i)
          expectedLogRatio (tilted p (C i) (η i)) (w i) (u i) -
            binaryEntropy (γ + η i * (1 - γ)) γ) ≤
      ∑ i, Real.log (total (u i) / total (w i)) := by
  exact Finset.sum_le_sum fun i _ => certificate _ _ (hw i) (hu i) _ (hC i) _ (hη i)

theorem parameter_certificate [DecidableEq H] [Fintype H] [Nonempty H]
    [Fintype R] [Fintype K] (p q : R → K → ℝ)
    (hp : ∀ r k, 0 < p r k) (hq : ∀ r k, 0 < q r k)
    (times : H → R → K → ℕ) (C : Finset H)
    (hC : 0 < eventMass (posterior (parameterMass p times)) C)
    (η : ℝ) (hη : 0 ≤ η ∧ η ≤ 1) :
    let w := parameterMass p times
    let γ := eventMass (posterior w) C
    let Q := tilted (posterior w) C η
    (∑ r, ∑ k, expectedUses Q times r k * Real.log (q r k / p r k)) -
      binaryEntropy (γ + η * (1 - γ)) γ ≤
      Real.log (total (parameterMass q times) / total w) := by
  dsimp only
  rw [← count_expansion p q hp hq]
  exact certificate _ _ (parameterMass_pos p hp times) (parameterMass_pos q hq times) C hC η hη

theorem positive_m_step [Fintype K]
    (p c : K → ℝ) (hp : isLaw p) (hpos : ∀ k, 0 < p k)
    (hc : ∀ k, 0 ≤ c k) (κ : ℝ) (hk : 0 < κ) :
    isLaw (smoothRow p c κ) ∧ (∀ k, 0 < smoothRow p c κ k) ∧
      κ * relativeEntropy p (smoothRow p c κ) ≤
        expectedLogRatio c p (smoothRow p c κ) := by
  let q := smoothRow p c κ
  let d := total c + κ
  have hd : 0 < d := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun k _ => hc k)) hk
  have hq (k : K) : 0 < q k :=
    div_pos (add_pos_of_nonneg_of_pos (hc k) (mul_pos hk (hpos k))) hd
  have hqMass : total q = 1 := by
    change (∑ k, (c k + κ * p k) / d) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (total c + κ * total p) / d = 1
    rw [hp.2, mul_one]
    exact div_self hd.ne'
  have hqLaw : isLaw q := ⟨fun k => (hq k).le, hqMass⟩
  refine ⟨hqLaw, hq, ?_⟩
  have hmass (k : K) : d * q k = c k + κ * p k := by
    change d * ((c k + κ * p k) / d) = _
    field_simp
  have heq : expectedLogRatio c p q - κ * relativeEntropy p q = d * relativeEntropy q p := by
    simp only [expectedLogRatio, relativeEntropy, logTerm_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc d, hmass, Real.log_div (hq k).ne' (hpos k).ne',
      Real.log_div (hpos k).ne' (hq k).ne']
    ring
  have hnn := mul_nonneg hd.le (relativeEntropy_nonnegative q p hqLaw hp hpos)
  linarith

theorem smoothed_row_optimal [Fintype K] (p c candidate : K → ℝ)
    (hp : isLaw p) (hpos : ∀ k, 0 < p k) (hc : ∀ k, 0 ≤ c k)
    (hcan : isLaw candidate) (hcanPos : ∀ k, 0 < candidate k)
    (κ : ℝ) (hk : 0 < κ) :
    (∑ k, (c k + κ * p k) * Real.log (candidate k)) ≤
      ∑ k, (c k + κ * p k) * Real.log (smoothRow p c κ k) := by
  obtain ⟨hLaw, hq, _⟩ := positive_m_step p c hp hpos hc κ hk
  let d := total c + κ
  have hd : 0 < d := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun k _ => hc k)) hk
  have hmass (k : K) : d * smoothRow p c κ k = c k + κ * p k := by
    change d * ((c k + κ * p k) / d) = _
    field_simp
  have heq :
      d * relativeEntropy (smoothRow p c κ) candidate =
        (∑ k, (c k + κ * p k) * Real.log (smoothRow p c κ k)) -
          (∑ k, (c k + κ * p k) * Real.log (candidate k)) := by
    simp only [relativeEntropy, logTerm_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc d, hmass, Real.log_div (hq k).ne' (hcanPos k).ne', mul_sub]
  have hnn := mul_nonneg hd.le (relativeEntropy_nonnegative _ _ hLaw hcan hcanPos)
  linarith

end AnnotatedSeedsChallenge
