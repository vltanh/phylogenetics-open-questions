module

public import VoteWeights.CrossLimit

@[expose] public noncomputable section

namespace VoteWeights

open Filter Finset Real
open scoped Topology

lemma bin_lower_chernoff (n : ℕ) (p t z : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) :
    binTail n p t ≤ exp (z*t - (1 - exp (-z)) * n * p) := by
  let term := fun i : ℕ => binMass n p i * exp (-z * i)
  have pn := hp.1
  have qn := sub_nonneg.mpr hp.2
  have tnn (i : ℕ) : 0 ≤ term i := by unfold term binMass; positivity
  have mgf : (∑ i ∈ range (n+1), term i) = (p * exp (-z) + (1-p))^n := by
    rw [add_pow]
    apply sum_congr rfl
    intro i _
    unfold term binMass
    rw [mul_comm (-z), exp_natCast_mul, mul_pow]
    ring
  calc
    _ ≤ ∑ i ∈ (range (n+1)).filter (fun (i : ℕ) => (i : ℝ) ≤ t), exp (z*t) * term i := by
      unfold binTail
      apply sum_le_sum
      intro i hi
      have hit := (mem_filter.mp hi).2
      have h : 1 ≤ exp (z*t + -z*i) := one_le_exp_iff.mpr (by nlinarith)
      rw [exp_add] at h
      have mass : 0 ≤ binMass n p i := by unfold binMass; positivity
      unfold term
      nlinarith [mul_le_mul_of_nonneg_left h mass]
    _ ≤ ∑ i ∈ range (n+1), exp (z*t) * term i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
        mul_nonneg (exp_pos _).le (tnn _)
    _ ≤ _ := by
      rw [← mul_sum, mgf, sub_eq_add_neg (z*t), exp_add]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [show -((1 - exp (-z)) * n * p) = (n : ℝ) * (-(1 - exp (-z)) * p) by ring,
        exp_natCast_mul]
      apply pow_le_pow_left₀ (by positivity)
      linarith [add_one_le_exp (-(1 - exp (-z)) * p)]

lemma ratio_log_nat_zero : Tendsto (fun m : ℕ => Real.log m / (m : ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma small_probability (a : ℝ) :
    Tendsto (fun m : ℕ => a * Real.log m / (m : ℝ)) atTop (𝓝 0) := by
  simpa only [mul_div_assoc, mul_zero] using ratio_log_nat_zero.const_mul a

private def uWeight (g : ℝ) (m : ℕ) := exp (-(1+g) * log m)

private lemma powersLimit (g : ℝ) (hg : 0 < g) :
    Tendsto (fun m : ℕ => (1 + uWeight g m)^m - 1 + 2^m * exp (-2*(m : ℝ)))
      atTop (𝓝 0) := by
  have mu : Tendsto (fun m : ℕ => (m : ℝ) * uWeight g m) atTop (𝓝 0) := by
    apply (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (logNatTop.const_mul_atTop hg))).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    dsimp only [Function.comp_apply, uWeight]
    have h := exp_log (show (0 : ℝ) < m by exact_mod_cast hm)
    convert_to exp (-(g * log m)) = exp (log m) * exp (-(1+g) * log m)
    · rw [h]
    rw [← exp_add]
    congr 1
    ring
  have a : Tendsto (fun m : ℕ => (1 + uWeight g m)^m) atTop (𝓝 1) :=
    by simpa using Real.tendsto_one_add_pow_exp_of_tendsto mu
  have b : Tendsto (fun m : ℕ => (2 : ℝ)^m * exp (-2*(m : ℝ))) atTop (𝓝 0) := by
    have h : 2 * exp (-2) < 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
      linarith [add_one_le_exp 2]
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).congr
    intro m
    rw [mul_pow, ← exp_natCast_mul, mul_comm (m : ℝ)]
  simpa only [sub_self, add_zero] using (a.sub_const 1).add b


private lemma powers_bound {X : Type} [DecidableEq X] (S : Finset X) (m : ℕ) (h : S.card = m)
    (F : Finset X → ℝ) (g : ℝ)
    (bound : ∀ A ∈ S.powerset, 2 ≤ A.card → A.card ≤ m/2 →
      F A ≤ uWeight g m ^ A.card + exp (-2*m)) :
    (∑ A ∈ S.powerset.filter (fun A => 2 ≤ A.card ∧ A.card ≤ m/2), F A) ≤
      (1 + uWeight g m)^m - 1 + 2^m * exp (-2*(m : ℝ)) := by
  let B := S.powerset.filter (fun A => 2 ≤ A.card ∧ A.card ≤ m/2)
  have sub : B ⊆ S.powerset.erase ∅ := by
    intro A ha
    obtain ⟨aa, l, _⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨by intro he; simp [he] at l, aa⟩
  have pos (A : Finset X) : 0 ≤ uWeight g m ^ A.card := by unfold uWeight; positivity
  have pp : (∑ A ∈ S.powerset, uWeight g m ^ A.card) = (1+uWeight g m)^m := by
    simpa [h] using (Finset.prod_one_add (f := fun _ : X => uWeight g m) S).symm
  calc
    _ ≤ ∑ A ∈ B, (uWeight g m ^ A.card + exp (-2*m)) := by
      apply sum_le_sum
      intro A hA
      obtain ⟨a, l, u⟩ := mem_filter.mp hA
      exact bound _ a l u
    _ ≤ (∑ A ∈ S.powerset.erase ∅, uWeight g m ^ A.card) +
        ∑ _A ∈ S.powerset, exp (-2*m) := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i))
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le))
    _ = _ := by
      have e := Finset.sum_erase_add _ (fun A : Finset X => uWeight g m ^ A.card)
        (show ∅ ∈ S.powerset by simp)
      rw [pp, card_empty, pow_zero] at e
      rw [show (∑ A ∈ S.powerset.erase ∅, uWeight g m ^ A.card) =
        (1+uWeight g m)^m - 1 by linarith]
      simp [card_powerset, h]

private lemma chernoff_slack (a c K : ℝ) (ha : 0 < a) (hc : 0 < c) (hk : c < K)
    (hK : degreeRate c K = 1) :
    ∃ z δ g : ℝ, 0 < z ∧ 0 < δ ∧ 0 < g ∧
      1 + g + z * (5*c/4) / 2 ≤ (1 - exp (-z)) * a * (K/a - 2*δ) := by
  let z := -log (c/K)
  have Kp := hc.trans hk
  have hz : 0 < z := neg_pos.mpr (log_neg (by positivity) ((div_lt_one Kp).mpr hk))
  have he : exp (-z) = c/K := by simpa [z] using exp_log (show 0 < c/K by positivity)
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  let g := z*c/8
  have hg : 0 < g := by unfold g; positivity
  refine ⟨z, g / ((1-exp (-z))*a), g, hz, by positivity, hg, ?_⟩
  have e : (1 - exp (-z)) * a * (K/a - 2*(g / ((1-exp (-z))*a))) =
      K - c - 2*g := by
    have div1 : (1-exp (-z))*a*(K/a) = K-c := by rw [he]; field_simp
    rw [mul_sub, div1]
    congr 1
    field_simp
  unfold degreeRate at hK
  rw [e]
  unfold g z
  linarith


private lemma exp_bound (m s n : ℕ) (t a z c δ g K h : ℝ)
    (hm : 0 < (m : ℝ)) (hs : 2 ≤ (s : ℝ)) (ha : 0 < a)
    (hz : 0 < z) (hc : 0 < c) (_hd : 0 < δ) (hh : 0 < h)
    (ht : t ≤ 5*c/4 * log m)
    (slack : 1 + g + z * (5*c/4) / 2 ≤ (1 - exp (-z)) * a * (K/a - 2*δ))
    (size : z * (5*c/4) ≤ (1 - exp (-z)) * a * h * m / 2)
    (scale : 4 ≤ (1 - exp (-z)) * a * h * log m)
    (small : (s : ℝ) ≤ δ*m → (s : ℝ) * ((K/a-2*δ)*m) ≤ n)
    (large : δ*m ≤ (s : ℝ) → h*m*m ≤ n) :
    exp (z*t - (1 - exp (-z)) * n * (a * log m / m)) ≤
      uWeight g m ^ s + exp (-2*(m : ℝ)) := by
  have b := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  have l := log_natCast_nonneg m
  have base := mul_le_mul_of_nonneg_left ht hz.le
  rcases le_total (s : ℝ) (δ*m) with q | q
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    unfold uWeight
    rw [← exp_natCast_mul, exp_le_exp]
    have bound := mul_le_mul_of_nonneg_right (small q)
      (show 0 ≤ (1-exp (-z))*a*log m / m by positivity)
    have calc1 : (s : ℝ) * ((K/a-2*δ)*m) * ((1-exp (-z))*a*log m / m) =
        (1-exp (-z))*a*(K/a-2*δ) * (s * log m) := by field_simp
    rw [calc1] at bound
    have gap := (mul_le_mul_of_nonneg_right slack (show 0 ≤ (s : ℝ)*log m by positivity)).trans bound
    have aux := mul_le_mul_of_nonneg_right hs (show 0 ≤ z*c*log m by positivity)
    rw [show (1-exp (-z))*n*(a*log m/m) = n*((1-exp (-z))*a*log m/m) by ring]
    linarith
  · apply le_add_of_nonneg_of_le (by unfold uWeight; positivity)
    rw [exp_le_exp]
    have bound := mul_le_mul_of_nonneg_right (large q)
      (show 0 ≤ (1-exp (-z))*a*log m / m by positivity)
    have calc1 : h*m*m*((1-exp (-z))*a*log m/m) =
        (1-exp (-z))*a*h*m*log m := by field_simp
    rw [calc1] at bound
    have aux := mul_le_mul_of_nonneg_right size l
    have aux' := mul_le_mul_of_nonneg_right scale hm.le
    rw [show (1-exp (-z))*n*(a*log m/m) = n*((1-exp (-z))*a*log m/m) by ring]
    linarith

lemma multiple_cuts_limit (X : ℕ → Type) [∀ m, DecidableEq (X m)]
    (S : (m : ℕ) → Finset (X m)) (card : ∀ m, (S m).card = m)
    (N : (m : ℕ) → Finset (X m) → ℕ)
    (a c K h : ℝ) (ha : 0 < a) (hc : 0 < c) (hk : c < K) (hh : 0 < h)
    (hK : degreeRate c K = 1)
    (t : ℕ → ℝ) (ht : ∃ C, ∀ᶠ m in atTop, |t m - c * log m| ≤ C)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ A ⊆ S m, (A.card : ℝ) ≤ δ*m →
      (A.card : ℝ) * ((K/a-2*δ)*m) ≤ N m A)
    (large : ∀ᶠ m in atTop, ∀ A ⊆ S m, A.card ≤ m/2 →
      h * (A.card : ℝ) * m ≤ N m A) :
    Tendsto (fun m => ∑ A ∈ (S m).powerset.filter (fun A => 2 ≤ A.card ∧ A.card ≤ m/2),
      binTail (N m A) (a * log m / m) (t m)) atTop (𝓝 0) := by
  obtain ⟨z,δ,g,hz,hd,hg,slack⟩ := chernoff_slack a c K ha hc hk hK
  have bp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hz))
  have pos : 0 < (1-exp (-z))*a*(h*δ) := by positivity
  have mtop := tendsto_natCast_atTop_atTop (R := ℝ)
  have bnd : ∀ᶠ m : ℕ in atTop, a*log m/m ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [(small_probability a).eventually (gt_mem_nhds zero_lt_one)] with m hm
    exact ⟨div_nonneg (mul_nonneg ha.le (log_natCast_nonneg _)) (by positivity), le_of_lt hm⟩
  apply squeeze_zero' _ _ (powersLimit g hg)
  · filter_upwards [bnd] with m hp
    apply sum_nonneg
    intro A _
    unfold binTail
    have hp' := sub_nonneg.mpr hp.2
    have p := hp.1
    apply sum_nonneg
    intro i _
    unfold binMass
    positivity
  · filter_upwards [mtop.eventually (eventually_gt_atTop 0),
      logNatTop.eventually (eventually_gt_atTop 0),
      (log_ratio t c ht).eventually (gt_mem_nhds (show c < 5*c/4 by linarith)),
      (mtop.const_mul_atTop pos).eventually (eventually_ge_atTop (2*z*(5*c/4))),
      (logNatTop.const_mul_atTop pos).eventually (eventually_ge_atTop 4),
      small δ hd, large, bnd] with m mpos lpos tbound size scale sm lg hp
    apply powers_bound _ _ (card m)
    intro A hu low high
    have sub := mem_powerset.mp hu
    apply (bin_lower_chernoff _ _ _ z hp hz).trans
    apply exp_bound _ _ _ _ _ _ c δ g K (h*δ) mpos (by exact_mod_cast low) ha hz hc hd
      (by positivity) ((div_lt_iff₀ lpos).mp tbound).le slack (by linarith) scale (sm A sub)
    intro cond
    apply le_trans _ (lg A sub high)
    have := mul_le_mul_of_nonneg_left cond (show 0 ≤ h*m by positivity)
    linarith

end VoteWeights
