module

public import NNISPRGap.Model
public import NNISPRGap.Factors

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 3** (`lem:scale`). Elementary consequences of the scale inequalities. -/
theorem scale_bounds {n : ℕ} (q : Scale n) :
    (1:ℝ) ≤ n ∧ 0 < q.L ∧ 0 < q.T ∧ q.T ≤ q.H ∧ q.s ≤ 1/4 ∧
    Real.exp (-1) ≤ 1-q.H := by
  have hn : 1 ≤ (n:ℝ) := by
    have hn' : 1 ≤ n := le_trans (by decide : 1 ≤ 5) q.nodes
    exact_mod_cast hn'
  have ht := q.spos.trans_le q.st
  have hth : q.T ≤ q.H :=
    (le_mul_of_one_le_left ht.le (by linarith only [hn] : 1 ≤ 4 * (n:ℝ))).trans q.th
  refine ⟨hn, by linarith only [q.large], ht, hth, q.st.trans (hth.trans q.small), ?_⟩
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) ?_) <;>
    linarith only [q.small]

theorem exp_loss {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    Real.exp (-2*x) ≤ 1-x := by
  rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) ?_)
  · linarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  · linarith only [hx.2]

theorem universal_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f : Report E X} (hf : reachable n f) (x : X) {a : E → ℝ} (ha : legal a)
    (hl : ∀ e, q.δ ≤ a e) (hu : total a ≤ q.H) :
    Real.exp (-3*(n:ℝ)*q.L) ≤ site f a x := by
  obtain ⟨z, hz, hc⟩ := hf x
  obtain ⟨hn, _, _, _, hs, hh⟩ := scale_bounds q
  have hnL : 1 ≤ (n:ℝ) * q.L :=
    one_le_mul_of_one_le_of_one_le hn (by linarith only [q.large])
  have hd : 0 ≤ q.δ / 3 := div_nonneg q.dpos.le (by norm_num)
  calc
    _ ≤ Real.exp ((n:ℝ) * (-2*q.L) + (-1)) := Real.exp_le_exp.mpr (by linarith only [hnL])
    _ = Real.exp (-2*q.L) ^ n * Real.exp (-1) := by rw [Real.exp_add, Real.exp_natCast_mul]
    _ ≤ (q.δ/3)^n * (1-q.H) :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le q.low _) hh
        (Real.exp_pos _).le (pow_nonneg hd _)
    _ ≤ (q.δ/3)^(flips z).card * (1 - total a) :=
      mul_le_mul (pow_le_pow_of_le_one hd (by linarith only [q.ds, hs]) hc)
        (sub_le_sub_left hu _) ((Real.exp_pos _).le.trans hh) (pow_nonneg hd _)
    _ ≤ _ := reconstruction ha hz q.dpos.le (fun e _ => hl e)

theorem trial_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    (hm : Fintype.card E ≤ 2*n) (f : Report E X) :
    Real.exp (-4*(n:ℝ)*q.s) ≤ site f (fun _ => q.s) (f 0) := by
  let a : E → ℝ := fun _ => q.s
  have hs : q.s ≤ 3/4 := by linarith only [(scale_bounds q).2.2.2.2.1]
  have ha : legal a := fun _ => ⟨q.spos.le, hs⟩
  have hsum : total a ≤ 2 * (n:ℝ) * q.s := by
    have hm' : (Fintype.card E:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hm
    simpa [total, a] using mul_le_mul_of_nonneg_right hm' q.spos.le
  have hsmall : total a ≤ 1/2 := by
    linarith only [hsum, q.th, q.small,
      mul_le_mul_of_nonneg_left q.st (Nat.cast_nonneg (α := ℝ) n)]
  have hnonneg : 0 ≤ total a := Finset.sum_nonneg fun e _ => (ha e).1
  calc
    _ ≤ Real.exp (-2 * total a) := Real.exp_le_exp.mpr (by linarith only [hsum])
    _ ≤ 1 - total a := exp_loss ⟨hnonneg, hsmall⟩
    _ ≤ site f a (f 0) := by
      simpa [flips] using reconstruction ha (f := f) (z := 0) rfl q.spos.le (fun _ _ => le_rfl)

end NNISPRGap
