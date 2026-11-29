module
public import IMAC.Defs

@[expose] public section
namespace IMAC

lemma bern_expect_const_mul (ps : List ℝ) (c : ℝ) (f : ℕ → ℝ) :
    bernExpect ps (fun k => c*f k) = c*bernExpect ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [bernExpect, ih]; ring

lemma bern_expect_div (ps : List ℝ) (c : ℝ) (f : ℕ → ℝ) :
    bernExpect ps (fun k => f k/c) = bernExpect ps f/c := by
  simp only [div_eq_mul_inv, mul_comm _ c⁻¹, bern_expect_const_mul]

lemma bern_expect_mono (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (f g : ℕ → ℝ)
    (hfg : ∀ k, f k ≤ g k) : bernExpect ps f ≤ bernExpect ps g := by
  induction ps generalizing f g with
  | nil => exact hfg 0
  | cons p ps ih =>
      have h0 := (hp p (by simp)).1
      have h1 := (hp p (by simp)).2
      have hrest : ∀ a ∈ ps, 0 ≤ a ∧ a ≤ 1 := fun a ha => hp a (by simp [ha])
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih hrest f g hfg) (by linarith))
        (mul_le_mul_of_nonneg_left (ih hrest _ _ (fun k => hfg (k+1))) h0)

lemma bern_mgf (ps : List ℝ) :
    bernExpect ps (fun k => (4 : ℝ)^k) = (ps.map (fun p => 1+3*p)).prod := by
  induction ps with
  | nil => simp [bernExpect]
  | cons p ps ih =>
      have shift : (fun k : ℕ => (4 : ℝ)^(k+1)) =
          (fun k => 4*(4 : ℝ)^k) := by funext k; rw [pow_succ]; ring
      simp only [bernExpect, shift, bern_expect_const_mul, ih, List.map_cons, List.prod_cons]
      ring

lemma bern_tail_mgf_bound (q : ℕ) (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    bernTail q ps ≤ (ps.map (fun p => 1+3*p)).prod/(4 : ℝ)^q := by
  unfold bernTail
  calc
    _ ≤ bernExpect ps (fun k => (4 : ℝ)^k/(4 : ℝ)^q) := by
      apply bern_expect_mono ps hp
      intro k
      by_cases hk : q ≤ k
      · simp only [if_pos hk]
        apply (le_div_iff₀ (by positivity)).2
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk)
      · simp only [if_neg hk]
        positivity
    _ = _ := by rw [bern_expect_div, bern_mgf]

lemma bern_mgf_product_bound (ps : List ℝ)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1/8) :
    (ps.map (fun p => 1+3*p)).prod ≤ (11/8 : ℝ)^ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have h0 := (hp p (by simp)).1
      have h1 := (hp p (by simp)).2
      have hrest : ∀ a ∈ ps, 0 ≤ a ∧ a ≤ 1/8 := fun a ha => hp a (by simp [ha])
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      have hs := ih hrest
      have hc : 1+3*p ≤ (11/8 : ℝ) := by linarith
      calc
        _ ≤ (1+3*p)*(11/8 : ℝ)^ps.length :=
          mul_le_mul_of_nonneg_left hs (by linarith)
        _ ≤ (11/8 : ℝ)*(11/8 : ℝ)^ps.length :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring

lemma amplification_constant (q : ℕ) :
    (11/8 : ℝ)^(2*q+1)/(4 : ℝ)^(q+1) ≤ (1/2 : ℝ)^(q+1) := by
  apply (div_le_iff₀ (by positivity)).2
  calc
    (11/8 : ℝ)^(2*q+1) = (11/8 : ℝ)*((11/8 : ℝ)^2)^q := by
      rw [pow_add, pow_mul, pow_one]
      ring
    _ ≤ 2*(2 : ℝ)^q :=
      mul_le_mul (by norm_num) (by gcongr; norm_num) (by positivity) (by norm_num)
    _ = (1/2 : ℝ)^(q+1)*(4 : ℝ)^(q+1) := by
      rw [← mul_pow]
      norm_num
      <;> simp [pow_succ, mul_comm]

/-- Independent block errors may have different probabilities. -/
theorem independent_bad_block_tail (q : ℕ) (ps : List ℝ)
    (hlen : ps.length = 2*q+1)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1/8) :
    bernTail (q+1) ps ≤ (1/2 : ℝ)^(q+1) := by
  have hp1 : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1 := by
    intro p h
    exact ⟨(hp p h).1, le_trans (hp p h).2 (by norm_num)⟩
  calc
    _ ≤ (ps.map (fun p => 1+3*p)).prod/(4 : ℝ)^(q+1) :=
      bern_tail_mgf_bound (q+1) ps hp1
    _ ≤ (11/8 : ℝ)^ps.length/(4 : ℝ)^(q+1) := by
      exact div_le_div_of_nonneg_right (bern_mgf_product_bound ps hp) (by positivity)
    _ = (11/8 : ℝ)^(2*q+1)/(4 : ℝ)^(q+1) := by rw [hlen]
    _ ≤ _ := amplification_constant q

/-- If a median is inaccurate, at least half the independent blocks failed. -/
theorem median_bad_count (q : ℕ) (y : Fin (2*q+1) → ℝ) (m b ε : ℝ)
    (hmedian : IsMedian q y m) (hbad : ε < |m-b|) :
    q+1 ≤ (Finset.univ.filter (fun i => ε < |y i-b|)).card := by
  rcases lt_abs.mp hbad with hhigh | hlow
  · apply hmedian.2.trans
    apply Finset.card_le_card
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hui, hi⟩
    apply Finset.mem_filter.mpr
    refine ⟨hui, ?_⟩
    have h : ε < y i-b := by linarith
    exact h.trans_le (le_abs_self _)
  · apply hmedian.1.trans
    apply Finset.card_le_card
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hui, hi⟩
    apply Finset.mem_filter.mpr
    refine ⟨hui, ?_⟩
    have h : ε < -(y i-b) := by linarith
    exact h.trans_le (neg_le_abs _)
end IMAC
