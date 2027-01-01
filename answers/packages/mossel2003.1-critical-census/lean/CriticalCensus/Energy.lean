module

public import CriticalCensus.Stride

@[expose] public noncomputable section

namespace CriticalCensus

/-- **Equation 3** (`eq:energy`). Sum of innovation energies as a quadratic form. -/
theorem energy_identity {d : ℕ} (B W : Channel d) (r : ℕ) (v : Vec d) :
    energy B W r v = form (gramian B W r) v := by
  unfold energy form gramian
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
    Matrix.vecMul_transpose]

private theorem energy_mono {d : ℕ} {B W : Channel d} (hW : ∀ v, 0 ≤ form W v)
    (v : Vec d) {a b : ℕ} (hab : a ≤ b) : energy B W a v ≤ energy B W b v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => hW _

private theorem energy_add {d : ℕ} (B W : Channel d) (a H : ℕ) (v : Vec d) :
    energy B W (a + H) v = energy B W a v + energy B W H ((B ^ a).mulVec v) := by
  unfold energy
  rw [Finset.sum_range_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_comm j a]

/-- For a fixed coefficient index, consecutive offsets leave room for disjoint observation
blocks of length `H`. Their energies telescope against the cumulative energy. -/
private theorem control_blocks {d : ℕ} {B W : Channel d} {H : ℕ}
    (hW : ∀ v, 0 ≤ form W v) {C : ℝ} (hC : 0 < C)
    (hobs : ∀ v, ‖v‖ ^ 2 ≤ C * energy B W H v) {p T n : ℕ} (hp : 0 < p)
    (hT : p * (T * H) ≤ n) (v : Vec d) :
    ∑ t ∈ Finset.range T, ‖(B ^ (n - p * ((t+1) * H))).mulVec v‖ ^ 2 ≤
      C * energy B W n v := by
  let start (t : ℕ) := n - p * (t * H)
  let E (t : ℕ) := energy B W (start t) v
  calc
    _ ≤ ∑ t ∈ Finset.range T, C * (E t - E (t+1)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hgap : start (t+1) + H ≤ start t := by
        have hend : p * ((t+1) * H) ≤ n :=
          (Nat.mul_le_mul_left p (Nat.mul_le_mul_right H (Finset.mem_range.mp ht))).trans hT
        have hstep : p * ((t+1) * H) = p * (t * H) + p * H := by
          rw [Nat.succ_mul, Nat.mul_add]
        have := Nat.le_mul_of_pos_left H hp
        unfold start
        omega
      have hblock := energy_mono (B := B) hW v hgap
      rw [energy_add] at hblock
      exact (hobs _).trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hblock) hC.le)
    _ = C * (E 0 - E T) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ C * energy B W n v := by
      have hE : 0 ≤ E T := Finset.sum_nonneg fun _ _ => hW _
      simpa [E, start] using mul_le_mul_of_nonneg_left (sub_le_self (E 0) hE) hC.le

private theorem stride_count {n m : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    n + 1 ≤ 2 * m * (n / m) := by
  have hq := Nat.le_mul_of_pos_right m (Nat.div_pos hn hm)
  have hr := Nat.mod_lt n hm
  have he := Nat.div_add_mod n m
  rw [Nat.mul_assoc]
  omega

private theorem control_large {d : ℕ} (hd : 0 < d) (B W : Channel d) {H : ℕ}
    (hH : 0 < H) (hs : spectralBound B) (ho : observed B W H) :
    ∃ K : ℝ, 0 < K ∧ leverage B W (d * H) K := by
  obtain ⟨D, hD, hstride⟩ := stride_control hd B hs
  obtain ⟨hW, C, hC, hobs⟩ := ho
  refine ⟨(2 * d * H : ℝ) * (D * (d * C)), by positivity, ?_⟩
  intro n hn v
  let T := n / (d * H)
  have hT : d * (T * H) ≤ n := by
    rw [Nat.mul_comm T H, ← Nat.mul_assoc]
    exact Nat.mul_div_le _ _
  have hcount : (n : ℝ) + 1 ≤ 2 * d * H * (T : ℝ) := by
    have h := stride_count (Nat.mul_pos hd hH) hn
    rw [← Nat.mul_assoc 2 d H] at h
    exact_mod_cast h
  have hsum : (T : ℝ) * ‖(B ^ n).mulVec v‖ ^ 2 ≤ D * (d * (C * energy B W n v)) := by
    calc
      _ = ∑ _t ∈ Finset.range T, ‖(B ^ n).mulVec v‖ ^ 2 := by simp
      _ ≤ ∑ t ∈ Finset.range T, D * ∑ p ∈ Finset.range d,
          ‖(B ^ (n - (p+1) * ((t+1) * H))).mulVec v‖ ^ 2 := by
        refine Finset.sum_le_sum fun t ht => hstride _ _ ?_ v
        exact (Nat.mul_le_mul_left d (Nat.mul_le_mul_right H (Finset.mem_range.mp ht))).trans hT
      _ ≤ D * ∑ _p ∈ Finset.range d, C * energy B W n v := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) hD.le
        exact control_blocks hW hC hobs (Nat.succ_pos p)
          ((Nat.mul_le_mul_right _ (Finset.mem_range.mp hp)).trans hT) v
      _ = _ := by simp
  calc
    _ ≤ 2 * (d : ℝ) * H * T * ‖(B ^ n).mulVec v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = 2 * (d : ℝ) * H * (T * ‖(B ^ n).mulVec v‖ ^ 2) := mul_assoc _ _ _
    _ ≤ 2 * (d : ℝ) * H * (D * (d * (C * energy B W n v))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by simp only [mul_assoc]

open scoped Matrix.Norms.Operator in
/-- **Lemma 6** (`lem:energy`). Control of the last power by the accumulated covariance. -/
theorem control_energy {d : ℕ} (hd : 0 < d) (B W : Channel d) {H : ℕ}
    (hH : 0 < H) (hs : spectralBound B) (ho : observed B W H) :
    ∃ K : ℝ, 0 < K ∧ leverage B W H K := by
  obtain ⟨K, hK, hlarge⟩ := control_large hd B W hH hs ho
  obtain ⟨hW, C, hC, hobs⟩ := ho
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.range (d * H)) (fun i => ‖B ^ i‖ ^ 2)
    (Finset.nonempty_range_iff.mpr (Nat.mul_pos hd hH).ne')
  let L := (d : ℝ) * H * (‖B ^ a‖ ^ 2 * C)
  refine ⟨max K L, hK.trans_le (le_max_left _ _), ?_⟩
  intro n hn v
  have hE : 0 ≤ energy B W n v := Finset.sum_nonneg fun _ _ => hW _
  by_cases h : d * H ≤ n
  · exact (hlarge n h v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  have hsmall : n < d * H := Nat.lt_of_not_ge h
  have hn' : (n : ℝ) + 1 ≤ d * (H : ℝ) := by exact_mod_cast hsmall
  have hop : ‖(B ^ n).mulVec v‖ ^ 2 ≤ ‖B ^ a‖ ^ 2 * ‖v‖ ^ 2 := by
    have hx := pow_le_pow_left₀ (norm_nonneg _) (Matrix.linfty_opNorm_mulVec (B ^ n) v) 2
    rw [mul_pow] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (ha n (Finset.mem_range.mpr hsmall))
      (sq_nonneg _))
  have hv := (hobs v).trans (mul_le_mul_of_nonneg_left (energy_mono hW v hn) hC.le)
  calc
    _ ≤ d * (H : ℝ) * (‖B ^ a‖ ^ 2 * (C * energy B W n v)) :=
      mul_le_mul hn' (hop.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
        (sq_nonneg _) (by positivity)
    _ = L * energy B W n v := by simp only [L, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE

end CriticalCensus
