module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

private theorem block_potential {Ω : Type} [Fintype Ω] {n : ℕ}
    {w : Distribution Ω} (hw : ∀ x, 0 < w x) (z : Ω)
    {B : Finset Ω} {u : Ω} (hu : u ∈ B) (hc : B.card ≤ 2*n) :
    ∑ v, mass w B v * potential w z v ≤ potential w z u + 2*n := by
  have hpoint (v : Ω) :
      w v * potential w z v ≤ w v * potential w z u + w u := by
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hw u) (hw v))) (hw v).le
    rw [Real.log_div (hw u).ne' (hw v).ne', mul_sub (w v) (_ / _),
      mul_div_cancel₀ _ (hw v).ne'] at h
    unfold potential
    linarith [hw v]
  have hW : 0 < ∑ v ∈ B, w v := Finset.sum_pos (fun v _ ↦ hw v) ⟨u, hu⟩
  have huW : w u ≤ ∑ v ∈ B, w v :=
    Finset.single_le_sum (fun v _ ↦ (hw v).le) hu
  simp only [mass, ite_mul, zero_mul, div_mul_eq_mul_div, Finset.sum_ite_mem_eq,
    ← Finset.sum_div]
  apply (div_le_iff₀' hW).mpr
  refine (Finset.sum_le_sum (fun v (_ : v ∈ B) ↦ hpoint v)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
    mul_add, mul_comm _ (2 * (n : ℝ))]
  exact add_le_add_right (mul_le_mul (by exact_mod_cast hc) huW (hw u).le (by positivity)) _

open scoped Classical in
private theorem heat_difference {Ω : Type} [Fintype Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} (hk : blocks n k) (x : Ω)
    (V : Distribution Ω) (c : ℝ) :
    c - ∑ y, heat w k x y * V y =
      ∑ B : Finset Ω, (if x ∈ B then k B else 0) *
        (c - ∑ y, mass w B y * V y) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hk.2.1 x, one_mul]
  unfold heat
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [ite_mul, zero_mul, mul_assoc]

/-- **Equation 12** (`eq:drift`). Expected log-weight improvement for the heat bath. -/
theorem log_drift {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    {w : Distribution Ω} {k : Finset Ω → ℝ} {z : Ω} {g : ℝ}
    (hn : 0 < n) (hw : ∀ x, 0 < w x) (hk : blocks n k) (hg : 0 < g)
    (hi : improves w z k g) :
    (∀ x, 0 ≤ potential w z x) ∧
      drift (heat w k) (potential w z) z (2*n) (g / (4*n)) := by
  constructor
  · obtain ⟨m, _, hmax⟩ := Finset.univ.exists_max_image (fun x ↦ Real.log (w x))
      ⟨z, Finset.mem_univ _⟩
    have hm : m = z := by
      by_contra h
      obtain ⟨_, _, _, y, _, hy⟩ := hi m h
      exact (hmax y (Finset.mem_univ _)).not_gt ((lt_add_of_pos_right _ hg).trans_le hy)
    subst m
    exact fun x ↦ sub_nonneg.mpr (hmax x (Finset.mem_univ _))
  · intro x
    rw [le_sub_comm, heat_difference hk]
    let _ : DecidableEq Ω := Classical.decEq Ω
    let d (B : Finset Ω) := potential w z x + 2*n - ∑ y, mass w B y * potential w z y
    have hd (B : Finset Ω) (_ : B ∈ Finset.univ) :
        0 ≤ (if x ∈ B then k B else 0) * d B := by
      by_cases hx : x ∈ B
      · rw [ite_eq_left hx]
        rcases (hk.1 B).eq_or_lt with h | h
        · rw [← h, zero_mul]
        · exact mul_nonneg h.le (sub_nonneg.mpr (block_potential hw z hx (hk.2.2 B h).2))
      · rw [ite_eq_right hx, zero_mul]
    split
    · exact Finset.sum_nonneg hd
    · rename_i hx
      obtain ⟨B, hxB, hB, y, hyB, hy⟩ := hi x hx
      refine le_trans ?_ (Finset.single_le_sum hd (Finset.mem_univ B))
      rw [ite_eq_left hxB]
      obtain ⟨hl, hc⟩ := hk.2.2 B hB
      have hden : 0 < 4 * (n : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hn)
      calc
        g / (4*n) ≤ k B * g := by
          apply (div_le_iff₀' hden).mpr
          simpa only [one_mul, mul_assoc] using
            mul_le_mul_of_nonneg_right ((div_le_iff₀' hden).mp hl) hg.le
        _ ≤ k B * d B := by
          apply mul_le_mul_of_nonneg_left _ hB.le
          have h := block_potential hw z hyB hc
          unfold d potential
          unfold potential at h
          linarith

end NNISPRGap
