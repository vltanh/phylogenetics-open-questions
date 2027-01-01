module

public import CriticalCensus.Coercive
public import CriticalCensus.Noise

@[expose] public noncomputable section

namespace CriticalCensus

private theorem row_identity {d b : ℕ} (M : Channel (d+1)) (w : Vec d)
    (i : Fin (d+1)) :
    lifted ((dual b M).mulVec w) i =
      Real.sqrt b * (M.mulVec (lifted w) i - M.mulVec (lifted w) (Fin.last d)) := by
  cases i using Fin.lastCases with
  | last => simp [lifted]
  | cast j =>
    simp only [lifted, Fin.lastCases_castSucc, Matrix.mulVec, dotProduct, dual]
    rw [Fin.sum_univ_castSucc (f := fun k => M j.castSucc k * Fin.lastCases (motive :=
        fun _ => ℝ) 0 w k), Fin.sum_univ_castSucc (f := fun k =>
        M (Fin.last d) k * Fin.lastCases (motive := fun _ => ℝ) 0 w k)]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero,
      ← Finset.sum_sub_distrib, Finset.mul_sum, sub_mul, mul_assoc]

private theorem pull_back {q : ℕ} {M : Channel q} (hM : Stochastic M) (n : ℕ)
    {i j : Fin q} (h : 0 < (M ^ (n+1)) i j) :
    ∃ k, 0 < (M ^ n) i k ∧ 0 < M k j := by
  rw [pow_succ, Matrix.mul_apply] at h
  by_contra! hn
  refine (not_le.mpr h) (Finset.sum_nonpos fun k _ => ?_)
  rcases le_or_gt ((M^n) i k) 0 with hk|hk
  · exact mul_nonpos_of_nonpos_of_nonneg hk (hM.1 k j)
  · exact mul_nonpos_of_nonneg_of_nonpos hk.le (hn k hk)

private theorem reachable {d b : ℕ} {M : Channel (d+1)} (hb : 2 ≤ b)
    (hM : Stochastic M) (n : ℕ) (v : Vec d)
    (hv : ∀ k < n, ∀ i j, 0 < M i j →
        lifted (((dual b M)^k).mulVec v) j = M.mulVec (lifted (((dual b M)^k).mulVec v)) i)
    {i j l : Fin (d+1)} (hj : 0 < (M^n) i j) (hl : 0 < (M^n) i l) :
    lifted v j = lifted v l := by
  induction n generalizing v j l with
  | zero =>
    simp [Matrix.one_apply] at hj hl
    have e₁ : i = j := by by_contra h; simp [h] at hj
    have e₂ : i = l := by by_contra h; simp [h] at hl
    rw [← e₁, ← e₂]
  | succ n ih =>
    obtain ⟨p,hp,hpj⟩ := pull_back hM n hj
    obtain ⟨s,hs,hsl⟩ := pull_back hM n hl
    have e := ih ((dual b M).mulVec v) (fun k hk a c hac => by
      simpa only [pow_succ, Matrix.mulVec_mulVec] using hv (k+1) (by omega) a c hac) hp hs
    rw [row_identity, row_identity] at e
    have he : (Real.sqrt b) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast
      (show 0 < b by omega)))
    have hstep := hv 0 (Nat.succ_pos n)
    simp only [pow_zero, Matrix.one_mulVec] at hstep
    rw [hstep p j hpj, hstep s l hsl]
    exact sub_left_inj.mp (mul_left_cancel₀ he e)

/-- **Lemma 5** (`lem:covariance`). Positivity of the accumulated covariance from a positive channel power. -/
theorem visible {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)} (hd : 0 < d)
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π)
    (hpow : ∀ i j, 0 < (M ^ H) i j) :
    observed (dual b M) (innovation M π) H := by
  have hw (v : Vec d) : 0 ≤ form (innovation M π) v := by
    rw [noise_variance π hM]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hπ.1 i).le
      (Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 i j) (sq_nonneg _))
  apply observation_bound hd hw
  intro v hv
  have rows (k : ℕ) (hk : k < H) (i j : Fin (d+1)) (hij : 0 < M i j) :
      lifted (((dual b M)^k).mulVec v) j = M.mulVec (lifted (((dual b M)^k).mulVec v)) i := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hw
      (((dual b M)^x).mulVec v))).mp hv k (Finset.mem_range.mpr hk)
    rw [noise_variance π hM] at hrow
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (hπ.1 a).le
      (Finset.sum_nonneg fun j _ => mul_nonneg (hM.1 a j) (sq_nonneg _)))).mp
      hrow i (Finset.mem_univ _)
    have hz := (mul_eq_zero.mp hi).resolve_left (hπ.1 i).ne'
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hM.1 i a) (sq_nonneg _))).mp hz j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left hij.ne'))
  ext j
  simpa [lifted] using reachable hb hM H v rows (hpow (Fin.last d) j.castSucc)
    (hpow (Fin.last d) (Fin.last d))

end CriticalCensus
