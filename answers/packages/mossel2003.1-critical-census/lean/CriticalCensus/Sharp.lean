module

public import CriticalCensus.Normal
public import CriticalCensus.Duality
public import CriticalCensus.Rotation
public import CriticalCensus.Profile

@[expose] public noncomputable section

namespace CriticalCensus

private theorem root_difference {d : ℕ} (π : Vec (d+1)) (b : ℕ) (a : Fin d)
    (S : Channel d) (w : Vec d) :
    dotProduct w (S.transpose.mulVec
      (centered b π 0 [a.castSucc] - centered b π 0 [Fin.last d])) = S.mulVec w a := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have e : centered b π 0 [a.castSucc] - centered b π 0 [Fin.last d] =
      (fun i => if i = a then (1 : ℝ) else 0) := by
    ext i
    have zero : List.count i.castSucc [Fin.last d] = 0 :=
      List.count_eq_zero_of_not_mem (by simp)
    by_cases hi : i = a
    · subst i
      simp [centered, counts, zero]
    · simp [centered, counts, zero, hi, Ne.symm hi]
  rw [e]
  simp [dotProduct]

private theorem compare_signal {n w c x : ℝ} (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (h : c ≤ n * w * x) :
    min (Real.sqrt (c / (1+w))) 1 / Real.sqrt (n+1) ≤ min (Real.sqrt x) 1 := by
  have ha : c / (1+w) ≤ x * (n+1) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 1+w)).mpr
    refine h.trans ?_
    rw [← sub_nonneg]
    ring_nf
    positivity
  apply le_min
  · rw [div_le_iff₀ (by positivity), ← Real.sqrt_mul hx]
    exact (min_le_left _ _).trans (Real.sqrt_le_sqrt ha)
  · rw [div_le_iff₀ (by positivity), one_mul]
    exact (min_le_right _ _).trans ((Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith))

private theorem signal_large {A D : ℝ} (ha : 0 < A) (hd : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, D / ((n:ℝ)+1) ≤ (A/2) / Real.sqrt ((n:ℝ)+1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((D/(A/2))^2)
  refine ⟨N, ?_⟩
  intro n hn
  have h : (D/(A/2))^2 ≤ (n:ℝ)+1 := by
    linarith [show (N:ℝ) ≤ n by exact_mod_cast hn]
  have hu := (div_le_iff₀ (by positivity : 0 < A/2)).mp
    ((Real.le_sqrt (by positivity) (by positivity)).mpr h)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)).trans ?_
  rw [mul_comm _ (A/2), mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

private theorem covariance_symm {d : ℕ} (M : Channel (d+1)) (π : Vec (d+1)) :
    (innovation M π).transpose = innovation M π := by
  ext i j
  simp only [Matrix.transpose_apply, innovation]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : i = j
  · subst i; rfl
  · simp [h, Ne.symm h, mul_comm]

theorem critical_distance {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {decode : ℕ → Vec d → Counts (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hH : 0 < H) (hM : Stochastic M)
    (hbound : Below b M) (hpow : ∀ i j, 0 < (M ^ H) i j)
    (ht : 0 < θ) (ht' : θ < 1) (hc : 1 ≤ C)
    (hD : Decodes b H M π decode) (hL : BlockEstimate b H M π θ C decode)
    (hπ : Stationary M π) (hG : GaussianRules (dual b M) (innovation M π) H C)
    (hR : RoundedProfile b H (dual b M) (innovation M π) π C decode)
    (hcrit : AtBoundary b M) :
    ∃ (i j : Fin (d+1)) (c : ℝ), 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      c / Real.sqrt ((n:ℝ)+1) ≤ distance b M n i j := by
  have hp : Primitive M := ⟨H, hH, hpow⟩
  have he := (reduced_spectrum hb hM hp hπ).2 hcrit
  have ho := visible hd hb hM hπ hpow
  let B := dual b M
  let W := innovation M π
  obtain ⟨a,u,v,c, hci, hmode⟩ := critical_mode B W he
  let w := form W u + form W v
  have hw : 0 ≤ w := add_nonneg (ho.1 _) (ho.1 _)
  let L := min (Real.sqrt (c / (1+w))) 1
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨g, hg, hgauss⟩ := normal_lower
  obtain ⟨D,hD',hprofile⟩ := census_profile hd hb hH hM hbound hpow ht ht' hc hD hL hπ hG hR
  obtain ⟨N, hN⟩ := signal_large (mul_pos hg hl) hD'
  refine ⟨a.castSucc, Fin.last d, g*L/2, by positivity, max N H, ?_⟩
  intro n hn
  have hn' := le_trans (le_max_right _ _) hn
  let m := (B^n).transpose.mulVec
    (centered b π 0 [a.castSucc] - centered b π 0 [Fin.last d])
  let x := form (gramian B W n)⁻¹ m
  obtain ⟨hx,hu⟩ := dual_cauchy B W (covariance_symm M π) ho hn' u m
  have hv := (dual_cauchy B W (covariance_symm M π) ho hn' v m).2
  have hh : c ≤ n * w * x := by
    have t := add_le_add hu hv
    unfold m at t
    rw [root_difference, root_difference, (hmode n).1, ← add_mul, (hmode n).2] at t
    exact t
  have lower : g * L / Real.sqrt ((n:ℝ)+1) ≤ PairProfile B W n
      (centered b π 0 [a.castSucc]) (centered b π 0 [Fin.last d]) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (compare_signal (Nat.cast_nonneg n) hw hx hh) hg.le).trans
        (hgauss (Real.sqrt x) (Real.sqrt_nonneg _))
  have upper := (abs_le.mp (hprofile n hn' a.castSucc (Fin.last d))).1
  have small := hN n (le_trans (le_max_left _ _) hn)
  change -(D / ((n:ℝ)+1)) ≤ _ - PairProfile B W n _ _ at upper
  have half : g*L/2 / Real.sqrt ((n:ℝ)+1) = (g*L / Real.sqrt ((n:ℝ)+1))/2 := by ring
  linarith only [half, lower, upper, small]

end CriticalCensus
