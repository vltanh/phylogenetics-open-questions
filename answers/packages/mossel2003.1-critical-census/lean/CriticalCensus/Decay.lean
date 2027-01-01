module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

theorem geometric_tail (k : ℕ) {β : ℝ} (h : 0 < β) (hl : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, β^n ≤ C / ((n:ℝ)+1)^k := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one k h.le hl).bddAbove_range
  have hβ : β ≤ C := by simpa using hC (Set.mem_range_self 1)
  refine ⟨C / β, div_pos (h.trans_le hβ) h, ?_⟩
  intro n
  rw [le_div_iff₀ (by positivity), le_div_iff₀ h, mul_comm (β^n), mul_assoc, ← pow_succ]
  simpa using hC (Set.mem_range_self (n+1))

theorem moment_decay (k : ℕ) {q b : ℕ} {M : Channel q} {A α : ℝ}
    (hb : 2 ≤ b) (hM : Stochastic M) (ha : 0 < A) (hp : 0 < α) (hl : α < 1) :
    ∃ E : ℝ, 0 < E ∧ ∀ u : ℕ → Vec q, (∀ i, u 0 i ≤ 1) →
      (∀ n i, (b:ℝ) * u (n+1) i ≤ (∑ j, M i j * u n j) + b * (A * α^(n+1))^2) →
      ∀ n i, u n i ≤ (E / ((n:ℝ)+1)^k)^2 := by
  have hb' : (1 : ℝ) < b := Nat.one_lt_cast.mpr hb
  have hb₀ := zero_lt_one.trans hb'
  have h₁ : 1 / (b : ℝ) < 1 := (div_lt_iff₀ hb₀).mpr (by simpa using hb')
  have h₂ : α^2 < 1 := pow_lt_one₀ hp.le hl (by decide)
  obtain ⟨β, hβ, hβ'⟩ := exists_between (max_lt h₁ h₂)
  obtain ⟨hdiv, hα⟩ := max_lt_iff.mp hβ
  have hβ₀ := (sq_nonneg α).trans_lt hα
  have hd : 0 < b * β - 1 := by
    rw [sub_pos, mul_comm]
    exact (div_lt_iff₀ hb₀).mp hdiv
  let D := max 1 (b * A^2 / (b * β - 1))
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ := zero_lt_one.trans_le hD
  have hD' : b * A^2 ≤ D * (b * β - 1) := (div_le_iff₀ hd).mp (le_max_right _ _)
  obtain ⟨C, hC, hpow⟩ := geometric_tail (k*2) hβ₀ hβ'
  refine ⟨Real.sqrt (D * C), Real.sqrt_pos.mpr (mul_pos hD₀ hC), ?_⟩
  intro u hu hrec
  have hbound (n : ℕ) (i : Fin q) : u n i ≤ D * β^n := by
    induction n generalizing i with
    | zero => simpa using (hu i).trans hD
    | succ n ih =>
      have hsum : (∑ j, M i j * u n j) ≤ D * β^n := by
        calc
          _ ≤ ∑ j, M i j * (D * β^n) := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ih j) (hM.1 i j)
          _ = _ := by rw [← Finset.sum_mul, hM.2 i, one_mul]
      have hpows : (α^(n+1))^2 ≤ β^n := by
        rw [← pow_mul', pow_mul]
        apply (pow_le_pow_left₀ (sq_nonneg α) hα.le (n+1)).trans
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) hβ'.le
      apply le_of_mul_le_mul_left _ hb₀
      calc
        _ ≤ _ := hrec n i
        _ ≤ D * β^n + D * (b * β - 1) * β^n := by
          rw [mul_pow, ← mul_assoc]
          exact add_le_add hsum (mul_le_mul_of_nonneg hD' hpows
            (mul_nonneg hb₀.le (sq_pos_of_pos ha).le) (by positivity))
        _ = _ := by rw [pow_succ]; ring
  intro n i
  calc
    _ ≤ _ := hbound n i
    _ ≤ D * (C / ((n:ℝ)+1)^(k*2)) := mul_le_mul_of_nonneg_left (hpow n) hD₀.le
    _ = _ := by rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_div_assoc]

end CriticalCensus
