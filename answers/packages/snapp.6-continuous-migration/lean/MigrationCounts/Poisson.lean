module

public import MigrationCounts.Consistency

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

theorem weights (q : ℝ) : HasSum (wt q) (Real.exp q) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp q

theorem wt_nn {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : 0 ≤ wt q k := by
  unfold wt
  positivity

theorem weighted {q : ℝ} (hq : 0 ≤ q) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun k => wt q k * a k) := by
  apply Summable.of_nonneg_of_le _ _ (weights q).summable
  · exact fun k => mul_nonneg (wt_nn hq k) (ha k).1
  · exact fun k => mul_le_of_le_one_right (wt_nn hq k) (ha k).2

theorem blend_le {q : ℝ} (hq : 0 ≤ q) (a b : ℕ → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) (hb : ∀ k, b k ∈ Set.Icc (0:ℝ) 1)
    (ε : ℝ) (he : ∀ k, a k ≤ b k + ε) :
    blend q a ≤ blend q b + ε := by
  have h := (weights q).mul_right ε
  have hl := (weighted hq a ha).tsum_le_tsum (fun k => by
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (he k) (wt_nn hq k))
    ((weighted hq b hb).add h.summable)
  rw [(weighted hq b hb).tsum_add h.summable, h.tsum_eq] at hl
  apply le_trans (div_le_div_of_nonneg_right hl (Real.exp_pos _).le)
  rw [add_div, mul_div_cancel_left₀ _ (Real.exp_pos q).ne']
  exact le_rfl

theorem blend_range {q : ℝ} (hq : 0 ≤ q) (a : ℕ → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) : blend q a ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (tsum_nonneg fun k => mul_nonneg (wt_nn hq k) (ha k).1)
    (Real.exp_pos q).le, ?_⟩
  rw [blend, div_le_iff₀ (Real.exp_pos q), one_mul]
  exact ((weighted hq a ha).tsum_le_tsum
    (fun k => mul_le_of_le_one_right (wt_nn hq k) (ha k).2)
    (weights q).summable).trans_eq (weights q).tsum_eq

theorem blend_add {q : ℝ} (hq : 0 ≤ q) (a b : ℕ → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) (hb : ∀ k, b k ∈ Set.Icc (0:ℝ) 1) :
    blend q a + blend q b = blend q (fun k => a k + b k) := by
  simp only [blend, mul_add, (weighted hq a ha).tsum_add (weighted hq b hb), add_div]

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

theorem epoch_range (f : Payoff D) (hf : RangeAt n f) (t : ℝ) (ht : 0 ≤ t) :
    RangeAt n (epoch R C.rate t f) := by
  exact fun x hx => blend_range (mul_nonneg C.positive.le ht) _
    (fun k => chain_range C _ hf k x hx)

theorem epoch_boundary (f : Payoff D) (hf : Boundary n f) (t : ℝ) (ht : 0 ≤ t) :
    Boundary n (epoch R C.rate t f) := by
  refine ⟨epoch_range C _ hf.1 t ht, ?_⟩
  intro x hx
  simp only [epoch, blend, fun k => (chain_boundary C _ hf k).2 x hx, mul_one, (weights _).tsum_eq,
    div_self (Real.exp_pos _).ne']

theorem epoch_close (f g : Payoff D) (hf : RangeAt n f) (hg : RangeAt n g)
    (ε : ℝ) (he : 0 ≤ ε) (h : CloseAt n f g ε) (t : ℝ) (ht : 0 ≤ t) :
    CloseAt n (epoch R C.rate t f) (epoch R C.rate t g) ε := by
  intro x hx
  have hq := mul_nonneg C.positive.le ht
  have hf' := fun k => chain_range C _ hf k x hx
  have hg' := fun k => chain_range C _ hg k x hx
  have h' := fun k => abs_le.mp (chain_close C _ _ ε he h k x hx)
  have h₁ := blend_le hq _ _ hf' hg' ε (fun k => by linarith [(h' k).2])
  have h₂ := blend_le hq _ _ hg' hf' ε (fun k => by linarith [(h' k).1])
  unfold epoch
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem epoch_consistency (f : Payoff D) (hf : RangeAt n f) (hs : Consistent n f)
    (t : ℝ) (ht : 0 ≤ t) : Consistent n (epoch R C.rate t f) := by
  intro x hx d
  unfold epoch
  rw [blend_add (mul_nonneg C.positive.le ht) _ _
    (fun k => chain_range C _ hf k _ (by rwa [size_gain]))
    (fun k => chain_range C _ hf k _ (by rwa [size_gain]))]
  simp only [fun k => chain_consistency R C.rate f hs k x hx d]

end MigrationCounts
