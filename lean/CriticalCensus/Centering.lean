module

public import CriticalCensus.Mixing
public import CriticalCensus.Moments
public import CriticalCensus.Decay

@[expose] public noncomputable section

namespace CriticalCensus

private theorem one_coord {q b : ℕ} {M : Channel q}
    (hM : Stochastic M) (n : ℕ) (i a : Fin q) (z A : ℝ) (h : 0 < A)
    (hm : moment b M a z n i ≤ A^2) :
    forest b M n [i] (fun t => |share b n a t - z|) ≤ A := by
  have aux := forest_mono hM b n [i]
    (f := fun t => 2 * A * |share b n a t - z|)
    (g := fun t => (share b n a t - z)^2 + A^2) (by
      intro t _
      nlinarith [sq_nonneg (|share b n a t - z| - A), sq_abs (share b n a t - z)])
  rw [forest_scale hM, forest_add, forest_const hM] at aux
  unfold moment at hm
  nlinarith

/-- **Lemma 9** (`lem:concentration`). Expected weighted error from the level composition. -/
theorem centered_defects {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ : ℝ} (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M)
    (hs : Stationary M π) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ D : ℝ, 0 < D ∧ Centering b M π θ D := by
  obtain ⟨A,α,hA,ha,hal,mix⟩ := mixing hM hp hs
  obtain ⟨E,hE,grow⟩ := moment_decay (2*(d+2)+3) hb hM hA ha hal
  obtain ⟨T,hT,htail⟩ := geometric_tail 3 ht ht'
  refine ⟨T + (1 + (d+1:ℕ) * E), by positivity, ?_⟩
  intro n i
  have ctrl (a : Fin (d+1)) :
      moment b M a (π a) n i ≤ (E / ((n:ℝ)+1)^(2*(d+2)+3))^2 := by
    refine grow (moment b M a (π a)) ?_ ?_ n i
    · intro j
      have hm := hs.1 a
      have hm' : π a ≤ 1 := (Finset.single_le_sum (f := π)
        (fun i _ => (hs.1 i).le) (Finset.mem_univ a)).trans_eq hs.2.1
      simp only [moment, forest, share, pow_zero, div_one]
      have hlo : (0:ℝ) ≤ counts [j] a := by positivity
      have hhi : (counts [j] a : ℝ) ≤ 1 := by
        exact_mod_cast (show counts [j] a ≤ 1 from List.count_le_length)
      nlinarith
    · intro k j
      rw [(branch_moments hM hb a (π a) k j).2]
      apply add_le_add le_rfl
      have hi := mix (k+1) j a
      have hh : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      refine mul_le_mul (by linarith) ?_ (sq_nonneg _) (Nat.cast_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
  unfold residual
  rw [forest_add, forest_const hM,add_div]
  apply add_le_add (htail n)
  rw [forest_add, forest_const hM,add_div,forest_scale hM,forest_sum hM]
  apply add_le_add le_rfl
  have e (a : Fin (d+1)) := one_coord hM n i a (π a) _ (by positivity) (ctrl a)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun a _ => e a)
  simp only [share, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ ((n:ℝ)+1)^(2*(d+2)))).trans ?_
  rw [pow_add]
  exact le_of_eq (by field_simp)

end CriticalCensus
