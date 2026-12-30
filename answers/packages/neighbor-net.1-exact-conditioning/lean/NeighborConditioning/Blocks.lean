module
public import NeighborConditioning.Certificates

@[expose] public noncomputable section
open Matrix
namespace NeighborConditioning.Certificates

variable {I J : Type*} [Fintype I] [Fintype J]

theorem loss_min_kkt [DecidableEq I] (M : Matrix J I ℝ) (d : J → ℝ)
    {w : I → ℝ} (hw : feasible w)
    (hmin : ∀ v, feasible v → loss M d w ≤ loss M d v) : kkt M d w := by
  have hvi : ∀ v, feasible v → 0 ≤ gradient M d w ⬝ᵥ (v - w) := by
    intro v hv
    let g := gradient M d w ⬝ᵥ (v - w)
    let c := sqNorm (M.mulVec (v - w))
    by_contra! hneg
    change g < 0 at hneg
    have hc : 0 ≤ c := sqNorm_nonneg _
    let t := min 1 (-g / (1 + c))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) (by positivity))
    have hu : t ≤ 1 := min_le_left _ _
    have hb : t * (1 + c) ≤ -g := (le_div_iff₀ (by positivity : 0 < 1 + c)).mp
      (min_le_right _ _)
    have hd := mul_neg_of_pos_of_neg ht (show g + t*c/2 < 0 by linarith)
    have hf : feasible (w + t • (v - w)) := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (hw i), mul_nonneg ht.le (hv i)]
    have h := sub_nonneg.mpr (hmin _ hf)
    rw [loss_difference, add_sub_cancel_left, dotProduct_smul, smul_eq_mul,
      Matrix.mulVec_smul] at h
    have he : sqNorm (t • M.mulVec (v - w)) = t^2*c := by
      simp only [c, sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    rw [he] at h
    change 0 ≤ t * g + t^2*c/2 at h
    linarith
  have hg : feasible (gradient M d w) := by
    intro i
    have hf : feasible (w + Pi.single i 1) := by
      intro j
      apply add_nonneg (hw j)
      simp only [Pi.single_apply]
      split <;> norm_num
    simpa only [add_sub_cancel_left, dotProduct_single_one] using hvi _ hf
  refine ⟨hw, hg, fun i => ?_⟩
  have h := hvi 0 (fun _ => le_rfl)
  rw [zero_sub, dotProduct_neg, dotProduct_comm] at h
  have hs : w i * gradient M d w i ≤ w ⬝ᵥ gradient M d w :=
    Finset.single_le_sum (f := fun j => w j * gradient M d w j)
      (fun j _ => mul_nonneg (hw j) (hg j)) (Finset.mem_univ i)
  exact le_antisymm (by linarith) (mul_nonneg (hw i) (hg i))

theorem inverse_kkt_exists [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) : ∃ z, kkt M d z := by
  let u := fun v : I → ℝ => (WithLp.toLp 2 v : EuclideanSpace ℝ I)
  let S := {x : EuclideanSpace ℝ I | feasible (N.mulVec x)}
  have hclosed : IsClosed S := by
    simp only [S, feasible, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le continuous_const
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hne : S.Nonempty := by
    use u 0
    change feasible (N.mulVec 0)
    rw [Matrix.mulVec_zero]
    exact fun _ => le_rfl
  obtain ⟨x, hx, he⟩ := hclosed.exists_infDist_eq_dist hne (u d)
  refine ⟨N.mulVec x, loss_min_kkt M d hx ?_⟩
  intro v hv
  have hm : u (M.mulVec v) ∈ S := by
    change feasible (N.mulVec (M.mulVec v))
    rwa [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  have h : dist (u d) x ≤ dist (u d) (u (M.mulVec v)) := he ▸ Metric.infDist_le_dist_of_mem hm
  have hh := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr h
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hh
  unfold loss sqNorm
  rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hNM, Matrix.one_mulVec]
  simp only [PiLp.sub_apply, u, Real.norm_eq_abs, sq_abs] at hh
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem safe_positive [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {w z y : I → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) (i : I)
    (hstrict : 2 * dualGap M d w y * sqNorm (N i) < w i ^ 2) :
    0 < z i ∧ gradient M d z i = 0 := by
  have hm := mul_le_mul_of_nonneg_left (fitted_error_certificate M d hw hz hy)
    (sqNorm_nonneg (N i))
  have hc := dot_sq_le (N i) (M.mulVec (w - z))
  have hi : N i ⬝ᵥ M.mulVec (w - z) = w i - z i := by
    change N.mulVec (M.mulVec (w - z)) i = _
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    rfl
  rw [hi] at hc
  have hn : z i ≠ 0 := by
    intro he
    rw [he, sub_zero] at hc
    linarith
  exact ⟨lt_of_le_of_ne (hz.1 i) hn.symm, (mul_eq_zero.mp (hz.2.2 i)).resolve_left hn⟩

def recover (N : Matrix I I ℝ) (d s : I → ℝ) : I → ℝ :=
  N.mulVec d + (N * N.transpose).mulVec s

theorem recover_gradient [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d z : I → ℝ) : recover N d (gradient M d z) = z := by
  unfold recover gradient
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul, mul_eq_one_comm.mp hNM,
    Matrix.transpose_one, Matrix.mul_one, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hNM,
    Matrix.one_mulVec, add_sub_cancel]

theorem recover_injective [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {s t : I → ℝ}
    (hd : (s - t) ⬝ᵥ (recover N d s - recover N d t) ≤ 0) : s = t := by
  let v := N.transpose.mulVec (s - t)
  have he : (s - t) ⬝ᵥ (recover N d s - recover N d t) = sqNorm v := by
    unfold recover
    rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
    change (s - t) ⬝ᵥ N.mulVec v = _
    rw [← Matrix.transpose_transpose N, Matrix.dotProduct_transpose_mulVec]
    simp only [v, sqNorm, dotProduct, pow_two]
  rw [he] at hd
  have hv : v = 0 := by
    funext i
    have hh : v i ^ 2 ≤ sqNorm v := Finset.single_le_sum (f := fun j => v j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hh.trans hd) (sq_nonneg _))
  have hz : M.transpose.mulVec v = 0 := by rw [hv, Matrix.mulVec_zero]
  unfold v at hz
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hNM, Matrix.transpose_one,
    Matrix.one_mulVec] at hz
  exact sub_eq_zero.mp hz

theorem restricted_unique [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) (Z F : Set I) {s t : I → ℝ}
    (hs : ∀ i, i ∉ Z → s i = 0) (ht : ∀ i, i ∉ Z → t i = 0)
    (hsZ : ∀ i ∈ Z, (i ∈ F → recover N d s i = 0) ∧
      (i ∉ F → 0 ≤ s i ∧ 0 ≤ recover N d s i ∧ s i * recover N d s i = 0))
    (htZ : ∀ i ∈ Z, (i ∈ F → recover N d t i = 0) ∧
      (i ∉ F → 0 ≤ t i ∧ 0 ≤ recover N d t i ∧ t i * recover N d t i = 0)) :
    s = t := by
  have hd : (s - t) ⬝ᵥ (recover N d s - recover N d t) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    simp only [Pi.sub_apply]
    by_cases hi : i ∈ Z
    · by_cases hf : i ∈ F
      · simp [(hsZ i hi).1 hf, (htZ i hi).1 hf]
      obtain ⟨hp, hq, he⟩ := (hsZ i hi).2 hf
      obtain ⟨hr, hu, hh⟩ := (htZ i hi).2 hf
      nlinarith [mul_nonneg hp hu, mul_nonneg hr hq]
    · simp only [hs i hi, ht i hi, sub_self, zero_mul, le_refl]
  exact recover_injective M N hNM d hd

theorem assemble_blocks {T : Type*} (N : Matrix I I ℝ) (d : I → ℝ)
    (Z F : Set I) (block : I → T) (part : T → I → ℝ) (s : I → ℝ)
    (hcut : ∀ i ∈ Z, ∀ j ∈ Z, block i ≠ block j → (N * N.transpose) i j = 0)
    (hout : ∀ i, i ∉ Z → s i = 0)
    (hpart : ∀ a i, i ∉ Z → part a i = 0)
    (hjoin : ∀ i ∈ Z, s i = part (block i) i)
    (hvalid : ∀ i ∈ Z, (i ∈ F → recover N d (part (block i)) i = 0) ∧
      (i ∉ F → 0 ≤ part (block i) i ∧ 0 ≤ recover N d (part (block i)) i ∧
      part (block i) i * recover N d (part (block i)) i = 0)) :
    ∀ i ∈ Z, (i ∈ F → recover N d s i = 0) ∧
      (i ∉ F → 0 ≤ s i ∧ 0 ≤ recover N d s i ∧ s i * recover N d s i = 0) := by
  intro i hi
  have he : recover N d s i = recover N d (part (block i)) i := by
    unfold recover
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ Z
    · by_cases hh : block i = block j
      · rw [hh, hjoin j hj]
      · rw [hcut i hi j hj hh, zero_mul, zero_mul]
    · rw [hout j hj, hpart _ _ hj]
  rw [he, hjoin i hi]
  exact hvalid i hi

theorem screened_recovery [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {w y : I → ℝ} (hw : feasible w) (hy : feasible (M.transpose.mulVec y))
    (Z : Set I) (hpos : ∀ i, i ∉ Z → 2 * dualGap M d w y * sqNorm (N i) < w i ^ 2)
    (F : Set I) (hzero : ∀ i ∈ F, 0 < M.transpose.mulVec y i ∧
      2 * dualGap M d w y * columnSq M i < (M.transpose.mulVec y i)^2)
    (s : I → ℝ) (hs : ∀ i, i ∉ Z → s i = 0)
    (hsZ : ∀ i ∈ Z, (i ∈ F → recover N d s i = 0) ∧
      (i ∉ F → 0 ≤ s i ∧ 0 ≤ recover N d s i ∧ s i * recover N d s i = 0)) :
    kkt M d (recover N d s) ∧ gradient M d (recover N d s) = s ∧
      ∀ v, feasible v → loss M d v ≤ loss M d (recover N d s) → v = recover N d s := by
  have he : ∀ z, kkt M d z → s = gradient M d z ∧ recover N d s = z := by
    intro z hz
    have ho : ∀ i, i ∉ Z → gradient M d z i = 0 :=
      fun i hi => (safe_positive M N hNM d hw hz hy i (hpos i hi)).2
    have hrec := recover_gradient M N hNM d z
    have hi : s = gradient M d z := by
      apply restricted_unique M N hNM d Z F hs ho hsZ
      intro i _
      rw [hrec, mul_comm]
      exact ⟨fun hf => safe_screen M d hw hz hy i (hzero i hf).1 (hzero i hf).2,
        fun _ => ⟨hz.2.1 i, hz.1 i, hz.2.2 i⟩⟩
    exact ⟨hi, by rw [hi, hrec]⟩
  obtain ⟨z, hz⟩ := inverse_kkt_exists M N hNM d
  obtain ⟨hgrad, hrec⟩ := he z hz
  rw [hrec]
  refine ⟨hz, hgrad.symm, fun v hv hvz => ?_⟩
  have hkv : kkt M d v := by
    apply loss_min_kkt M d hv
    intro u hu
    have hk := kkt_optimal M d hz hu
    linarith [sqNorm_nonneg (M.mulVec (u - z))]
  exact (he v hkv).2.symm.trans hrec

theorem face_unique [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) (F : Set I) {s t : I → ℝ}
    (hs : ∀ i, i ∉ F → s i = 0) (ht : ∀ i, i ∉ F → t i = 0)
    (hsF : ∀ i ∈ F, recover N d s i = 0) (htF : ∀ i ∈ F, recover N d t i = 0) :
    s = t := by
  have hd : (s - t) ⬝ᵥ (recover N d s - recover N d t) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    simp only [Pi.sub_apply]
    by_cases hi : i ∈ F
    · simp [hsF i hi, htF i hi]
    · simp [hs i hi, ht i hi]
  exact recover_injective M N hNM d hd

theorem exact_face_exists [DecidableEq I] (M N : Matrix I I ℝ) (hNM : N * M = 1)
    (d : I → ℝ) {w y : I → ℝ} (hw : feasible w) (hy : feasible (M.transpose.mulVec y))
    (Z : Set I) (hpos : ∀ i, i ∉ Z → 2 * dualGap M d w y * sqNorm (N i) < w i ^ 2)
    (C : Set I) (_hCZ : C ⊆ Z)
    (hcut : ∀ i ∈ C, ∀ j ∈ Z, j ∉ C → (N * N.transpose) i j = 0) :
    ∃ (F : Set I) (s : I → ℝ), F ⊆ C ∧
      (∀ i ∈ C, 0 < M.transpose.mulVec y i →
        2 * dualGap M d w y * columnSq M i < (M.transpose.mulVec y i)^2 → i ∈ F) ∧
      (∀ i, i ∉ F → s i = 0) ∧ (∀ i ∈ F, recover N d s i = 0) ∧
      feasible s ∧ ∀ i ∈ C, 0 ≤ recover N d s i := by
  classical
  obtain ⟨z, hz⟩ := inverse_kkt_exists M N hNM d
  let s := fun i => if i ∈ C then gradient M d z i else 0
  have he : ∀ i ∈ C, recover N d s i = z i := by
    intro i hi
    trans recover N d (gradient M d z) i
    · unfold recover
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ C
      · rw [show s j = gradient M d z j from ite_eq_left hj]
      rw [show s j = 0 from ite_eq_right hj]
      by_cases h : j ∈ Z
      · rw [hcut i hi j h hj, zero_mul, zero_mul]
      · rw [(safe_positive M N hNM d hw hz hy j (hpos j h)).2]
    · rw [recover_gradient M N hNM]
  refine ⟨{i | i ∈ C ∧ z i = 0}, s, fun i hi => hi.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi ht hu => ⟨hi, safe_screen M d hw hz hy i ht hu⟩
  · intro i hi
    by_cases hc : i ∈ C
    · have hn : z i ≠ 0 := fun heq => hi ⟨hc, heq⟩
      exact (ite_eq_left hc).trans ((mul_eq_zero.mp (hz.2.2 i)).resolve_left hn)
    · exact ite_eq_right hc
  · exact fun i hi => (he i hi.1).trans hi.2
  · intro i
    unfold s
    split
    · exact hz.2.1 i
    · exact le_rfl
  · intro i hi
    rw [he i hi]
    exact hz.1 i

end NeighborConditioning.Certificates
