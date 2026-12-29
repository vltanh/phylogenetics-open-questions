module

public import ConfidenceNetworks.SiteDefs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem heads_le (b : Fin n → Bool) : heads b ≤ n := by
  simpa [heads] using card_filter_le univ (fun i => b i = true)

theorem fair_nonneg (n k : ℕ) : 0 ≤ fair n k :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem fair_push (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (n+1), fair n k * g k = ∑ b : Fin n → Bool, (1/2 : ℝ)^n * g (heads b) := by
  simp only [fair, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [sum_ite_eq, ite_eq_left
    (mem_range.mpr (Nat.lt_succ_of_le (heads_le b)))]

theorem before_top (n : ℕ) : before n (n+1) = 1 := by
  have h := fair_push n (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow] at h
  simpa [before] using h

theorem spread_mono {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    Monotone (fun k => spread n k u) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold spread
  rw [before, before, sum_range_succ]
  linarith [mul_nonneg hu.1 (fair_nonneg n (k+1)),
    mul_le_of_le_one_left (fair_nonneg n k) hu.2]

theorem site_interval {A : Type*} (f : A → ℝ → ℝ) (hf : ∀ x, Monotone (f x))
    (x : Fin n → A) (v : Fin n → ℝ) (u L H : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (siteInterval f x v u L H).OrdConnected := by
  have h : Monotone (fun z => heads (siteWord f x v z)) := by
    intro a b hab
    refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, ?_⟩
    exact decide_eq_true ((of_decide_eq_true (mem_filter.mp hi).2).trans (hf (x i) hab))
  exact Set.ordConnected_Ici.inter (Set.ordConnected_Ioc.preimage_mono ((spread_mono hu n).comp h))

theorem tie_cdf (a p t : ℝ) (hp : 0 ≤ p) :
    p * volume.real {u : ℝ | u ∈ Set.Icc (0:ℝ) 1 ∧ a + u*p ≤ t} = min t (a+p) - min t a := by
  rcases eq_or_lt_of_le hp with he | he
  · rw [← he]
    simp
  have heq : {u : ℝ | u ∈ Set.Icc (0:ℝ) 1 ∧ a + u*p ≤ t} =
      Set.Icc 0 (min 1 ((t - a) / p)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff, le_div_iff₀ he]
    exact and_assoc.trans (and_congr_right fun _ => and_congr_right fun _ =>
      (le_sub_iff_add_le'.symm))
  rw [heq, measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal',
    mul_max_of_nonneg _ _ hp, mul_zero, mul_min_of_nonneg _ _ hp, mul_one,
    mul_div_cancel₀ _ he.ne']
  rcases le_total t a with hl | hl
  · rw [min_eq_left (hl.trans (by linarith)), min_eq_left hl, sub_self,
      max_eq_right ((min_le_right _ _).trans (sub_nonpos.mpr hl))]
  · rw [min_eq_right hl, max_eq_left (le_min hp (sub_nonneg.mpr hl))]
    rcases le_total t (a+p) with hr | hr
    · rw [min_eq_right (by linarith : t-a ≤ p), min_eq_left hr]
    · rw [min_eq_left (by linarith : p ≤ t-a), min_eq_right hr]
      ring

theorem tie_chance (n k : ℕ) {L H : ℝ} (hl : L ≤ H) :
    fair n k * tieChance n k L H =
      (min H (before n (k+1)) - min L (before n (k+1))) -
      (min H (before n k) - min L (before n k)) := by
  let V := fun t => {u : ℝ | u ∈ Set.Icc (0:ℝ) 1 ∧ spread n k u ≤ t}
  have h : V L ⊆ V H := fun _ hu => ⟨hu.1, hu.2.trans hl⟩
  have hM : MeasurableSet (V L) :=
    measurableSet_Icc.inter (measurableSet_le (show Measurable (spread n k) by unfold spread; fun_prop) measurable_const)
  have hF : volume (V H) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; finiteness) (measure_mono (fun _ hv => hv.1))
  have heq : {u : ℝ | u ∈ Set.Icc (0:ℝ) 1 ∧ spread n k u ∈ Set.Ioc L H} = V H \ V L := by
    ext u
    simp only [V, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioc, ← not_le]
    tauto
  have hb : before n (k+1) = before n k + fair n k := sum_range_succ _ _
  unfold tieChance
  rw [heq, measureReal_sdiff h hM hF, mul_sub, hb]
  unfold V spread
  rw [tie_cdf _ _ _ (fair_nonneg _ _), tie_cdf _ _ _ (fair_nonneg _ _)]
  ring

theorem fair_coverage (n : ℕ) {L H : ℝ} (hl : 0 ≤ L) (hh : H ≤ 1) (hle : L ≤ H) :
    ∑ b : Fin n → Bool, (1/2 : ℝ)^n * tieChance n (heads b) L H = H - L := by
  rw [← fair_push n (fun k => tieChance n k L H)]
  simp only [tie_chance n _ hle]
  rw [sum_range_sub (fun k => min H (before n k) - min L (before n k)),
    before_top, min_eq_left hh, min_eq_left (hle.trans hh), show before n 0 = 0 by simp [before],
    min_eq_right (hl.trans hle), min_eq_right hl, sub_self, sub_zero]

end ConfidenceNetworks
