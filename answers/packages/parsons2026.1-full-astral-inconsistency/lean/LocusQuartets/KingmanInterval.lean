module

public import LocusQuartets.Kingman

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

variable {m n : ℕ}

/-- Fraction of the uniformly chosen ordered pairs that join two marked lines. -/
def visibleFraction (n m : ℕ) : ℝ :=
  (pairs m).card / ((pairs n).card : ℝ)

theorem visibleFraction_unit (h : m ≤ n) :
    0 ≤ visibleFraction n m ∧ visibleFraction n m ≤ 1 := by
  have hs := Finset.card_le_card (visible_subset (Fin.castLEEmb h))
  rw [visible_card] at hs
  unfold visibleFraction
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hs) (by positivity)⟩

theorem visibleFraction_rate (hn : 2 ≤ n) (m : ℕ) :
    (n.choose 2 : ℝ) * visibleFraction n m = m.choose 2 := by
  have hc (j : ℕ) : (j.choose 2 : ℝ) = (pairs j).card / (2 : ℝ) := by
    rw [Nat.cast_choose_two, pairs_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  rw [hc n, hc m, visibleFraction]
  have := (pairs_pos hn).ne'
  field_simp

theorem pair_thinning (e : Fin m ↪ Fin n) (hm : 2 ≤ m) (yes : Pair m → ℝ) (a : ℝ) :
    pairMean (onPair e yes (fun _ => a)) =
      visibleFraction n m * pairMean yes + (1 - visibleFraction n m) * a := by
  have hle : m ≤ n := by simpa using Fintype.card_le_of_embedding e
  have hn := (pairs_pos (hm.trans hle)).ne'
  have hsum : ∑ q ∈ pairs m, yes q = (pairs m).card * pairMean yes :=
    (mul_div_cancel₀ _ (pairs_pos hm).ne').symm
  rw [pairMean, sum_visible e yes _ a (by intros; rfl), hsum, visibleFraction]
  field_simp

/-- Uniformization uses a fixed upper bound `n` on the number of lineages.
After a hidden or inactive pair, the mask can depend on the entire past.
The first visible pair is scored by `yes`, and no such pair by `idle`. -/
def firstVisible (mask : MaskRule) (h : m ≤ n) (yes : Pair m → ℝ) (idle : ℝ) :
    ℕ → History → History → ℝ
  | 0, _, _ => idle
  | k+1, u, v => pairMean (onPair (mask n m h u v) yes
      (fun p => firstVisible mask h yes idle k (record p :: u) v))

theorem firstVisible_ticks (mask : MaskRule) (h : m ≤ n) (hm : 2 ≤ m)
    (yes : Pair m → ℝ) (idle : ℝ) (k : ℕ) (u v : History) :
    firstVisible mask h yes idle k u v =
      (1 - visibleFraction n m)^k * idle +
        (1 - (1 - visibleFraction n m)^k) * pairMean yes := by
  induction k generalizing u with
  | zero => simp [firstVisible]
  | succ k ih =>
    rw [firstVisible]
    simp only [ih]
    rw [pair_thinning _ hm, pow_succ]
    ring

private theorem poisson_powers (a q : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-a) * a ^ k / k.factorial * q ^ k)
      (Real.exp (-(a * (1-q)))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (a*q)).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -a + a*q = -(a*(1-q)) by ring] at h
  exact h.congr_fun fun k => by rw [mul_pow]; ring

/-- Conditional on any past, before the end of an interval of length `t` the
first visible pair has the uniform law and the waiting rate is `m.choose 2`.
The number of proposals has Poisson mean `n.choose 2 * t`. -/
theorem firstVisible_interval (mask : MaskRule) (h : m ≤ n) (hm : 2 ≤ m)
    (yes : Pair m → ℝ) (idle : ℝ) {t : ℝ} (ht : 0 ≤ t) (u v : History) :
    HasSum (fun k : ℕ =>
      Real.exp (-((n.choose 2 : ℝ) * t)) * ((n.choose 2 : ℝ) * t)^k / k.factorial *
        firstVisible mask h yes idle k u v)
      (Real.exp (-((m.choose 2 : ℝ) * t)) * idle +
        (1 - Real.exp (-((m.choose 2 : ℝ) * t))) * pairMean yes) := by
  let a := (n.choose 2 : ℝ) * t
  have h₀ : HasSum (fun k : ℕ => Real.exp (-a) * a ^ k / k.factorial) 1 :=
    ProbabilityTheory.hasSum_one_poissonMeasure ⟨a, by unfold a; positivity⟩
  have h₁ := poisson_powers a (1 - visibleFraction n m)
  have e : a * visibleFraction n m = (m.choose 2 : ℝ) * t := by
    unfold a
    rw [mul_right_comm, visibleFraction_rate (hm.trans h)]
  rw [sub_sub_cancel, e] at h₁
  refine ((h₁.mul_right idle).add ((h₀.sub h₁).mul_right (pairMean yes))).congr_fun ?_
  intro k
  rw [firstVisible_ticks mask h hm]
  unfold a
  ring

/-- Expectation of a visible ranked history after a fixed number of pair
proposals in the full forest, allowing inactive slots after mergers. -/
def maskedTicks (f : History → ℝ) (mask : MaskRule) (n : ℕ) :
    (k m : ℕ) → m ≤ n → History → History → ℝ
  | 0, _, _, _, v => f v
  | k+1, m, h, u, v =>
    if 2 ≤ m then
      let e := mask n m h u v
      pairMean (onPair e
        (fun q => maskedTicks f mask n k (m-1) (by omega)
          (record (e.prodMap e q) :: u) (record q :: v))
        (fun p => maskedTicks f mask n k m h (record p :: u) v))
    else f v

/-- Only the marked forest is needed to implement the thinned transition. -/
def ticks (f : History → ℝ) (n : ℕ) : ℕ → ℕ → History → ℝ
  | 0, _, v => f v
  | k+1, m, v => if 2 ≤ m then
      visibleFraction n m * pairMean (fun q : Pair m => ticks f n k (m-1) (record q :: v)) +
        (1 - visibleFraction n m) * ticks f n k m v
    else f v

theorem maskedTicks_eq (f : History → ℝ) (mask : MaskRule) (n k m : ℕ)
    (h : m ≤ n) (u v : History) :
    maskedTicks f mask n k m h u v = ticks f n k m v := by
  induction k generalizing m u v with
  | zero => rfl
  | succ k ih =>
    rw [maskedTicks, ticks]
    by_cases hm : 2 ≤ m
    · simp only [ite_eq_left hm, ih, pair_thinning _ hm]
    · simp only [ite_eq_right hm]

theorem pairMean_bound {n : ℕ} {g : Pair n → ℝ} {B : ℝ} (hn : 2 ≤ n)
    (hg : ∀ p, |g p| ≤ B) : |pairMean g| ≤ B := by
  rw [pairMean, abs_div, abs_of_pos (pairs_pos hn), div_le_iff₀ (pairs_pos hn), mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using
    (pairs n).sum_le_card_nsmul (fun p => |g p|) B (fun p _ => hg p)

theorem ticks_bound {f : History → ℝ} {B : ℝ} (hf : ∀ v, |f v| ≤ B)
    (n k m : ℕ) (h : m ≤ n) (v : History) : |ticks f n k m v| ≤ B := by
  induction k generalizing m v with
  | zero => exact hf _
  | succ k ih =>
    rw [ticks]
    split
    · rename_i hm
      obtain ⟨ha,hb⟩ := visibleFraction_unit h
      have hc := pairMean_bound (g := fun q : Pair m => ticks f n k (m-1) (record q :: v)) hm
        (fun q => ih (m-1) (by omega) _)
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg (sub_nonneg.mpr hb)]
      exact (add_le_add (mul_le_mul_of_nonneg_left hc ha)
        (mul_le_mul_of_nonneg_left (ih m h v) (sub_nonneg.mpr hb))).trans (le_of_eq (by ring))
    · exact hf _

/-- A Poisson number of pair proposals yields the finite interval transition.
The result tests the entire visible history, including the event of no merger. -/
theorem interval_restriction {f : History → ℝ} {B : ℝ} (hf : ∀ v, |f v| ≤ B)
    (mask : MaskRule) (h : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (u v : History) :
    HasSum (fun k : ℕ =>
      Real.exp (-((n.choose 2 : ℝ) * t)) * ((n.choose 2 : ℝ) * t)^k / k.factorial *
        maskedTicks f mask n k m h u v)
      (∑' k : ℕ,
        Real.exp (-((n.choose 2 : ℝ) * t)) * ((n.choose 2 : ℝ) * t)^k / k.factorial *
          ticks f n k m v) := by
  simp only [maskedTicks_eq]
  apply Summable.hasSum
  have h₀ := (ProbabilityTheory.hasSum_one_poissonMeasure
    ⟨(n.choose 2 : ℝ) * t, by positivity⟩).mul_right B
  apply h₀.summable.of_norm_bounded
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ Real.exp (-((n.choose 2 : ℝ) * t)) * ((n.choose 2 : ℝ) * t)^k / k.factorial)]
  exact mul_le_mul_of_nonneg_left (ticks_bound hf n k m h v) (by positivity)

end LocusQuartets.Kingman
