module

public import BlobLevels.MinimaxDefs

@[expose] public noncomputable section

open BlobLevels Finset Filter
open scoped Topology

namespace BlobLevelsProof

lemma weighted_obstruction (falseCost missCost gap fp fn : ℝ)
    (hfalse : 0 < falseCost) (hmiss : 0 < missCost) (htv : 1 - gap ≤ fp + fn) :
    weightedMinimaxBound falseCost missCost gap ≤ max (falseCost * fp) (missCost * fn) := by
  unfold weightedMinimaxBound
  rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos hfalse hmiss)]
  have h₁ := mul_le_mul_of_nonneg_left htv (mul_pos hfalse hmiss).le
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left (falseCost * fp) (missCost * fn)) hmiss.le
  have h₃ := mul_le_mul_of_nonneg_right (le_max_right (falseCost * fp) (missCost * fn)) hfalse.le
  linarith

lemma sum_mass (n : ℕ) (δ : ℝ) : ∑ x : Sample n, mass δ x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin 3)
    (fun _ j => (if j = 0 then 1/3+δ else 1/3-δ/2))]
  exact prod_eq_one fun _ _ => by norm_num [Fin.sum_univ_succ]; ring

lemma mass_sq (n : ℕ) (δ : ℝ) :
    ∑ x : Sample n, mass δ x ^ 2 = (1/3 + 3/2 * δ^2)^n := by
  unfold mass
  simp_rw [← prod_pow]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin 3)
    (fun _ j => (if j = 0 then 1/3+δ else 1/3-δ/2)^2)]
  have h : ∑ j : Fin 3, (if j = 0 then 1/3+δ else 1/3-δ/2)^2 = 1/3 + 3/2 * δ^2 := by
    norm_num [Fin.sum_univ_succ]
    ring
  simp only [h,prod_const,card_univ,Fintype.card_fin]

lemma tv_bound (n : ℕ) (δ : ℝ) : tv n δ ≤ Real.sqrt ((1+9*δ^2/2)^n-1) / 2 := by
  have h : ∑ x : Sample n, |mass 0 x - mass δ x| ^ 2 =
      (1/3 + 3/2 * δ^2)^n - (1/3 : ℝ)^n := by
    have h0 (x : Sample n) : mass 0 x = (1/3 : ℝ)^n := by simp [mass]
    simp_rw [sq_abs,sub_sq]
    rw [sum_add_distrib,sum_sub_distrib,mass_sq,mass_sq]
    simp only [h0,← mul_sum,sum_mass]
    ring_nf
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.le_sqrt_of_sq_le
  refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
  rw [h]
  simp only [card_univ,Sample,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    mul_sub,← mul_pow]
  ring

lemma tv_power {n : ℕ} (δ : ℝ) (k : Sample n → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) 1) :
    power k δ - power k 0 ≤ tv n δ := by
  have hh (x : Sample n) :
      mass δ x * k x - mass 0 x * k x ≤
        (|mass 0 x - mass δ x| - (mass 0 x - mass δ x)) / 2 := by
    rcases le_total (mass 0 x) (mass δ x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [(hk x).2]
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [(hk x).1]
  have ht := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [← sum_div,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_mass,sum_mass,sub_self,
    sub_zero] at ht
  exact ht

lemma quartet_lower (n : ℕ) (f m δ : ℝ) (hf : 0 < f) (hm : 0 < m)
    (k : Sample n → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) 1) :
    weightedMinimaxBound f m (Real.sqrt ((1+9*δ^2/2)^n-1) / 2) ≤ worst f m k δ := by
  apply weighted_obstruction f m _ _ _ hf hm
  linarith [tv_power δ k hk,tv_bound n δ]

lemma sharp_minimax (n : ℕ) (f m r : ℝ) (hf : 0 < f) (hm : 0 < m)
    (hr : 0 < r) (_hr' : r ≤ 2/3) :
    (∀ k : Sample n → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) 1) →
      ∀ M : ℝ, (∀ δ ∈ Set.Ioo (0:ℝ) r, worst f m k δ ≤ M) → f*m/(f+m) ≤ M) ∧
    (∃ k : Sample n → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ δ ∈ Set.Ioo (0:ℝ) r, worst f m k δ = f*m/(f+m)) := by
  constructor
  · intro k hk M hu
    have hc : Continuous (worst f m k) := by
      unfold worst power
      refine continuous_const.max (continuous_const.mul (continuous_const.sub ?_))
      refine continuous_finsetSum _ (fun x _ => Continuous.mul ?_ continuous_const)
      unfold mass
      apply continuous_finsetProd
      intro i _
      by_cases h : x i = 0 <;> simp only [h,ite_true,ite_false] <;> fun_prop
    have h0 : worst f m k 0 ≤ M :=
      le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0))
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun _ h => hu _ h)
    simpa [weightedMinimaxBound,tv] using
      (weighted_obstruction f m 0 (power k 0) (1 - power k 0) hf hm (by linarith)).trans h0
  have hfm := add_pos hf hm
  refine ⟨fun _ => m/(f+m),fun _ => ⟨by positivity,(div_le_one hfm).mpr (by linarith)⟩,?_⟩
  intro δ _
  unfold worst power
  simp only [← sum_mul,sum_mass,one_mul]
  have ha : f * (m / (f + m)) = f*m/(f+m) := by ring
  have hb : m * (1 - m / (f + m)) = f*m/(f+m) := by field_simp; ring
  rw [ha,hb,max_self]

end BlobLevelsProof
