module
public import BOne.MeanBounds

public noncomputable section
open scoped BigOperators
open Finset Filter Finset.HasAntidiagonal
namespace BOne

private theorem cat_pos (n : ℕ) : 0 < (cat n : ℝ) := by
  have h := mass_pos .pda (n+1) (by omega)
  rw [mass_pda] at h
  exact_mod_cast h

private theorem pda_count_nonneg (n k : ℕ) : 0 ≤ (fringeCount .pda n k : ℝ) := by
  rw [fringeCount]
  positivity

private theorem pda_count_sum (m : ℕ) :
    (∑ k ∈ Ico 2 (m+3), (fringeCount .pda (m+3) k : ℝ)) = m+1 := by
  let f : ℕ → ℝ := fun i => (m+2-i+1 : ℕ) * (cat (m+2-i) : ℝ) * cat i
  have hc : (∑ i ∈ range (m+3), f i) = (2*(m : ℝ)+5)*cat (m+2) := by
    have hg :
        (∑ p ∈ antidiagonal (m+2), (p.2+1 : ℕ) * (cat p.2 : ℝ) * cat p.1) =
          ∑ i ∈ range (m+3), f i :=
      Nat.sum_antidiagonal_eq_sum_range_succ_mk (f := fun p =>
        (p.2+1 : ℕ) * (cat p.2 : ℝ) * cat p.1) (m+2)
    rw [← hg]
    let g : ℕ × ℕ → ℝ := fun p => (p.2+1 : ℕ) * (cat p.2 : ℝ) * cat p.1
    change (∑ p ∈ antidiagonal (m+2), g p) = _
    have hswap := Nat.sum_antidiagonal_swap (n := m+2) (f := g)
    have h₂ :
        2 * (∑ p ∈ antidiagonal (m+2), g p) =
          ((m : ℝ)+4) * cat (m+3) := by
      rw [two_mul]
      conv_lhs => arg 2; rw [← hswap]
      rw [← sum_add_distrib]
      have hCat : (cat (m+3) : ℝ) =
          ∑ p ∈ antidiagonal (m+2), (cat p.1 : ℝ) * cat p.2 := by
        simp only [cat_eq]
        exact_mod_cast catalan_succ' (m+2)
      rw [hCat, mul_sum]
      apply sum_congr rfl
      intro p hp
      have he : (p.1 : ℝ) + p.2 = m+2 := by exact_mod_cast mem_antidiagonal.mp hp
      simp only [g, Prod.swap]
      push_cast
      linear_combination ((cat p.1 : ℝ) * cat p.2) * he
    have hstep : ((m : ℝ)+4) * (cat (m+3) : ℝ) =
        2*(2*m+5)*(cat (m+2) : ℝ) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (cat_succ_mul (m+2))
      push_cast at h
      linear_combination h
    linarith
  rw [sum_range_succ (f := f), sum_range_succ' (f := f)] at hc
  have fzero : f 0 = (m+3 : ℕ) * (cat (m+2) : ℝ) := by
    have hz : cat 0 = 1 := rfl
    simp only [f, Nat.sub_zero, hz, Nat.cast_one, mul_one]
  have ftop : f (m+2) = cat (m+2) := by
    have hz : cat 0 = 1 := rfl
    simp [f, hz]
  rw [fzero, ftop] at hc
  rw [sum_Ico_eq_sum_range, show m+3-2 = m+1 by omega]
  have hf : ∀ i ∈ range (m+1),
      (fringeCount .pda (m+3) (2+i) : ℝ) = f (i+1) / cat (m+2) := by
    intro i hi
    simp only [fringeCount, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, f]
    rw [show m+3-(2+i)=m+2-(i+1) by omega,
      show 2+i-1=i+1 by omega, show m+3-1=m+2 by omega]
  rw [sum_congr rfl hf, ← sum_div]
  apply (div_eq_iff (cat_pos _).ne').mpr
  push_cast at hc
  linarith

private theorem cat_consecutive_limit :
    Tendsto (fun n : ℕ => (cat n : ℝ) / cat (n+1)) atTop (nhds (1/4)) := by
  have hEq (n : ℕ) : (cat n : ℝ) / cat (n+1) = 1/4 + (3/4) * (2*(n : ℝ)+1)⁻¹ := by
    have h : ((n : ℝ)+2) * (cat (n+1) : ℝ) = 2*(2*n+1)*(cat n : ℝ) := by
      exact_mod_cast cat_succ_mul n
    have hc := (cat_pos (n+1)).ne'
    have hn : 2*(n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    linear_combination -2*h
  simp_rw [hEq]
  have ha : Tendsto (fun n : ℕ => 2*(n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have hb := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ha
  simpa using (tendsto_const_nhds (x := (1/4 : ℝ))).add (hb.const_mul (3/4))

private theorem cat_fixed_limit (d : ℕ) :
    Tendsto (fun n : ℕ => (cat n : ℝ) / cat (n+d)) atTop (nhds ((1/4)^d)) := by
  induction d with
  | zero =>
    simpa only [add_zero, pow_zero, div_self (cat_pos _).ne'] using tendsto_const_nhds
  | succ d ih =>
    rw [pow_succ]
    have hshift : Tendsto (fun n : ℕ => n+d) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k => ⟨k, fun n h => by omega⟩
    apply (ih.mul (cat_consecutive_limit.comp hshift)).congr'
    apply Eventually.of_forall
    intro n
    change (cat n : ℝ) / cat (n+d) * ((cat (n+d) : ℝ) / cat (n+d+1)) = (cat n : ℝ) / cat (n+(d+1))
    rw [← Nat.add_assoc]
    field_simp [(cat_pos (n+d)).ne']

theorem pda_fringe_limit (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (fringeCount .pda n k : ℝ)/n) atTop (nhds (limitMass .pda k : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  rw [Nat.add_comm 1 d] at hk ⊢
  have hshape : Tendsto (fun n : ℕ => (n+1 : ℕ) / ((n+d+1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have he (n : ℕ) : (n+1 : ℕ) / ((n+d+1 : ℕ) : ℝ) = 1 - (d : ℝ) * ((n+d+1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      have h : ((n : ℝ)+d+1) ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [he]
    have ha : Tendsto (fun n : ℕ => ((n+d+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => by exact_mod_cast (show n ≤ n+d+1 by omega))
        tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ha).const_mul (d : ℝ))
  have hlim : ((limitMass .pda (d+1) : ℚ) : ℝ) = (1/4)^d * (cat d : ℝ) := by
    rw [limitMass, Nat.add_sub_cancel]
    push_cast
    rw [div_pow]
    simp [div_eq_mul_inv, mul_comm]
  have h := ((hshape.mul (cat_fixed_limit d)).mul_const (cat d : ℝ))
  rw [one_mul, ← hlim] at h
  have hshift : Tendsto (fun n : ℕ => n-(d+1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨k+d+1, fun n hn => by omega⟩
  apply (h.comp hshift).congr'
  refine eventually_atTop.mpr ⟨d+1, fun n hn => ?_⟩
  simp only [Function.comp_apply, fringeCount, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Nat.add_sub_cancel]
  have h₁ : n-(d+1)+d+1=n := by omega
  have h₂ : n-(d+1)+d=n-1 := by omega
  rw [h₁, h₂]
  ring


theorem limiting_mean_pda :
    Tendsto (fun n : ℕ => (mean .pda n : ℝ)/n) atTop (nhds (slope .pda)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL⟩ := exists_nat_gt (3/ε)
  have hLpos : 0 < L := by
    have h : (0 : ℝ) < L := (by positivity : (0 : ℝ) < 3/ε).trans hL
    exact_mod_cast h
  let K := 2^L
  have hK : 2 ≤ K := by
    change 2^1 ≤ 2^L
    exact Nat.pow_le_pow_right (by decide) (show 1 ≤ L by omega)
  let c := (Nat.clog 2 (K+1) : ℝ)⁻¹
  have hclog : Nat.clog 2 K ≤ Nat.clog 2 (K+1) := Nat.clog_mono_right _ (by omega)
  rw [show Nat.clog 2 K = L by exact Nat.clog_pow 2 L (by decide)] at hclog
  have hclogR : (L : ℝ) ≤ Nat.clog 2 (K+1) := by exact_mod_cast hclog
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcε : c < ε/3 := by
    refine (inv_anti₀ (show 0 < (L : ℝ) by exact_mod_cast hLpos) hclogR).trans_lt ?_
    rw [inv_eq_one_div, div_lt_iff₀ (show 0 < (L : ℝ) by exact_mod_cast hLpos)]
    have hh := (div_lt_iff₀ hε).mp hL
    nlinarith
  let term (n k : ℕ) : ℝ := ((fringeCount .pda n k : ℝ)/n) * (tau .pda k : ℝ)
  have ht :
      Tendsto (fun n : ℕ => ∑ k ∈ Icc 2 K, term n k) atTop (nhds (slopePartial .pda K : ℝ)) := by
    rw [slopePartial, Rat.cast_sum]
    simp only [Rat.cast_mul]
    refine tendsto_finsetSum _ fun k hk => ?_
    exact (pda_fringe_limit k (mem_Icc.mp hk).1).mul_const _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε/3) (by positivity)
  refine ⟨max N (K+1), fun n hn => ?_⟩
  have hNK : K+1 ≤ n := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := by omega
  have hsplit : (mean .pda n : ℝ)/n =
      (∑ k ∈ Icc 2 K, term n k) + ∑ k ∈ Ico (K+1) n, term n k := by
    rw [fringe_mean_pda n (by omega), Rat.cast_sum, sum_div]
    simp only [Rat.cast_mul, term]
    rw [show Icc 2 K = Ico 2 (K+1) by ext k; simp]
    rw [sum_Ico_consecutive _ (by omega) hNK]
    apply sum_congr rfl
    intro k _
    ring
  have hmass : (∑ k ∈ Ico 2 n, (fringeCount .pda n k : ℝ)/n) ≤ 1 := by
    rw [← sum_div]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn3
    rw [hm, Nat.add_comm 3 m, pda_count_sum m]
    exact (div_le_one (by positivity)).mpr (by push_cast; linarith)
  have htail : 0 ≤ (∑ k ∈ Ico (K+1) n, term n k) ∧
      (∑ k ∈ Ico (K+1) n, term n k) ≤ c := by
    constructor
    · apply sum_nonneg
      intro k _
      exact mul_nonneg (div_nonneg (pda_count_nonneg _ _) (by positivity))
        (by exact_mod_cast tau_nonneg .pda k)
    · calc
        _ ≤ ∑ k ∈ Ico (K+1) n, ((fringeCount .pda n k : ℝ)/n)*c := by
          apply sum_le_sum
          intro k hk
          have hkn := (mem_Ico.mp hk).1
          have hq := (Rat.cast_le (K := ℝ)).mpr (tau_le_inv_clog .pda k (by omega))
          rw [Rat.cast_inv, Rat.cast_natCast] at hq
          have hkc : (Nat.clog 2 (K+1) : ℝ) ≤ Nat.clog 2 k := by
            exact_mod_cast Nat.clog_mono_right 2 hkn
          exact mul_le_mul_of_nonneg_left
            (hq.trans (inv_anti₀
              (by exact_mod_cast Nat.clog_pos (by decide) (show 1 < K+1 by omega)) hkc))
            (div_nonneg (pda_count_nonneg _ _) (by positivity))
        _ ≤ c := by
          rw [← sum_mul]
          apply mul_le_of_le_one_left hc
          apply le_trans _ hmass
          exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) le_rfl)
            fun k _ _ => div_nonneg (pda_count_nonneg _ _) (by positivity)
  have habs : dist ((mean .pda n : ℝ)/n) (∑ k ∈ Icc 2 K, term n k) ≤ c := by
    rw [Real.dist_eq, hsplit, add_sub_cancel_left, abs_of_nonneg htail.1]
    exact htail.2
  have hc2 := certified_tail .pda K hK
  have habs2 : dist (slopePartial .pda K : ℝ) (slope .pda) ≤ c := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg hc2.1]
    apply hc2.2.trans
    rw [slopeError, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast, Rat.cast_sum,
      div_eq_mul_inv]
    exact mul_le_of_le_one_left hc (by
      have h := sum_nonneg (s := Icc 2 K) (fun k _ => limitMass_nonneg .pda k)
      linarith)
  have hmid := hN n ((le_max_left _ _).trans hn)
  have htri := dist_triangle ((mean .pda n : ℝ)/n) (∑ k ∈ Icc 2 K, term n k) (slope .pda)
  have hmidtri := dist_triangle (∑ k ∈ Icc 2 K, term n k) (slopePartial .pda K : ℝ) (slope .pda)
  linarith

end BOne
