module

public import CriticalCensus.Mixing

@[expose] public noncomputable section

namespace CriticalCensus

variable {q d : ℕ}

private theorem spectrum_iff_vector (M : Channel q) (z : ℂ) :
    z ∈ spectrum ℂ (M.map Complex.ofReal) ↔
    ∃ x : Fin q → ℂ, (M.map Complex.ofReal).mulVec x = z • x ∧ x ≠ 0 := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

private def project (x : Fin (d+1) → ℂ) : Fin d → ℂ :=
  fun i => x i.castSucc - x (Fin.last d)

private theorem project_kernel {x : Fin (d+1) → ℂ} (hx : project x = 0) :
    x = fun _ => x (Fin.last d) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · exact sub_eq_zero.mp (congrFun hx j)

private theorem project_smul (z : ℂ) (x : Fin (d+1) → ℂ) :
    project (z • x) = z • project x := by
  funext i
  simp only [project, Pi.smul_apply, smul_sub]

private theorem mulVec_constant {M : Channel q} (hM : Stochastic M) (c : ℂ) :
    (M.map Complex.ofReal).mulVec (fun _ => c) = fun _ => c := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_mul,
    ← Complex.ofReal_sum, hM.2, Complex.ofReal_one, one_mul]

/-- Subtracting the last coordinate removes the constant part before applying the channel. -/
private theorem dual_project (b : ℕ) {M : Channel (d+1)} (hM : Stochastic M)
    (x : Fin (d+1) → ℂ) :
    ((dual b M).map Complex.ofReal).mulVec (project x) =
      (Real.sqrt b : ℂ) • project ((M.map Complex.ofReal).mulVec x) := by
  let y := x - fun _ => x (Fin.last d)
  have hy : project ((M.map Complex.ofReal).mulVec y) =
      project ((M.map Complex.ofReal).mulVec x) := by
    unfold y
    rw [Matrix.mulVec_sub, mulVec_constant hM]
    funext i
    simp only [project, Pi.sub_apply, sub_sub_sub_cancel_right]
  rw [← hy]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, dual, Complex.ofReal_mul,
    Complex.ofReal_sub, project, Pi.smul_apply, smul_eq_mul, y, Pi.sub_apply]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [sub_self, mul_zero, add_zero, ← Finset.sum_sub_distrib, ← sub_mul,
    Finset.mul_sum, mul_assoc]

private theorem project_eigenvalue (b : ℕ) {M : Channel (d+1)} (hM : Stochastic M)
    {z : ℂ} (hz : z ∈ spectrum ℂ (M.map Complex.ofReal)) (hz1 : z ≠ 1) :
    (Real.sqrt b : ℂ) * z ∈ spectrum ℂ ((dual b M).map Complex.ofReal) := by
  obtain ⟨x, hx, hx0⟩ := (spectrum_iff_vector M z).mp hz
  refine (spectrum_iff_vector _ _).mpr ⟨project x, ?_, ?_⟩
  · rw [dual_project b hM, hx, project_smul, smul_smul]
  intro h
  have hc := project_kernel h
  have hfix : (M.map Complex.ofReal).mulVec x = x :=
    (congrArg (M.map Complex.ofReal).mulVec hc).trans ((mulVec_constant hM _).trans hc.symm)
  have hs : (z - 1) • x = 0 := by rw [sub_smul, one_smul, ← hx, hfix, sub_self]
  exact hz1 (sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hx0))

private theorem mean_constant {M : Channel q} {π : Vec q} (hπ : Stationary M π) (c : ℂ) :
    dotProduct (fun i => (π i : ℂ)) (fun _ => c) = c := by
  rw [dotProduct, ← Finset.sum_mul, ← Complex.ofReal_sum, hπ.2.1, Complex.ofReal_one, one_mul]

private theorem mean_mulVec {M : Channel q} {π : Vec q} (hπ : Stationary M π)
    (x : Fin q → ℂ) :
    dotProduct (fun i => (π i : ℂ)) ((M.map Complex.ofReal).mulVec x) =
      dotProduct (fun i => (π i : ℂ)) x := by
  have h : Matrix.vecMul (fun i => (π i : ℂ)) (M.map Complex.ofReal) =
      fun i => (π i : ℂ) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, hπ.2.2]
  rw [Matrix.dotProduct_mulVec, h]

private theorem eq_of_project_mean {M : Channel (d+1)} {π : Vec (d+1)}
    (hπ : Stationary M π) {x y : Fin (d+1) → ℂ} (hp : project x = project y)
    (hm : dotProduct (fun i => (π i : ℂ)) x = dotProduct (fun i => (π i : ℂ)) y) :
    x = y := by
  have hk : project (x - y) = 0 := by
    funext i
    simp only [project, Pi.sub_apply, Pi.zero_apply]
    rw [sub_sub_sub_comm]
    exact sub_eq_zero.mpr (congrFun hp i)
  have hc := project_kernel hk
  have h : dotProduct (fun i => (π i : ℂ)) (x - y) = 0 := by
    rw [dotProduct_sub, hm, sub_self]
  rw [hc, mean_constant hπ] at h
  exact sub_eq_zero.mp (hc.trans (funext fun _ => h))

open Filter Topology in
private theorem fixed_constant {M : Channel q} {π : Vec q}
    (hM : Stochastic M) (hp : Primitive M) (hπ : Stationary M π)
    {x : Fin q → ℂ} (hx : (M.map Complex.ofReal).mulVec x = x) :
    x = fun _ => dotProduct (fun i => (π i : ℂ)) x := by
  obtain ⟨A, α, _, hα, hα', hmix⟩ := mixing hM hp hπ
  have hlimit (i j : Fin q) : Tendsto (fun n : ℕ => (M ^ n) i j) atTop (𝓝 (π j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => hmix n i j) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα').const_mul A
  have hpowers (n : ℕ) : ((M ^ n).map Complex.ofReal).mulVec x = x := by
    change ((M ^ n).map Complex.ofRealHom).mulVec x = x
    rw [Matrix.map_pow]
    induction n with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      exact hx
  funext i
  have ht : Tendsto (fun n : ℕ => ((M ^ n).map Complex.ofReal).mulVec x i)
      atTop (𝓝 (dotProduct (fun j => (π j : ℂ)) x)) := by
    simp only [Matrix.mulVec, Matrix.map_apply, dotProduct]
    exact tendsto_finsetSum _ fun j _ => (hlimit i j).ofReal.mul_const (x j)
  simp only [hpowers] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- A zero-mean lift of a reduced eigenvector is a nonconstant eigenvector
of the original channel. -/
private theorem lift_eigenvalue {b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 0 < b) (hM : Stochastic M) (hp : Primitive M) (hπ : Stationary M π)
    {w : ℂ} (hw : w ∈ spectrum ℂ ((dual b M).map Complex.ofReal)) :
    ∃ z ∈ spectrum ℂ (M.map Complex.ofReal), z ≠ 1 ∧ (Real.sqrt b : ℂ) * z = w := by
  obtain ⟨v, hv, hv0⟩ := (spectrum_iff_vector _ _).mp hw
  let z := w / (Real.sqrt b : ℂ)
  have hr : (Real.sqrt b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr hb)).ne'
  have hwz : (Real.sqrt b : ℂ) * z = w := mul_div_cancel₀ w hr
  let p : Fin (d+1) → ℂ := fun i => π i
  let y : Fin (d+1) → ℂ := Fin.lastCases 0 v
  let x := y - fun _ => dotProduct p y
  have hx : project x = v := by
    funext i
    simp [project, x, y]
  have hx0 : x ≠ 0 := by
    intro h
    apply hv0
    rw [← hx, h]
    funext i
    simp [project]
  have hmean : dotProduct p x = 0 := by
    unfold x p
    rw [dotProduct_sub, mean_constant hπ, sub_self]
  have hproj : project ((M.map Complex.ofReal).mulVec x) = project (z • x) := by
    have h : (Real.sqrt b : ℂ) • project ((M.map Complex.ofReal).mulVec x) =
        (Real.sqrt b : ℂ) • project (z • x) := by
      rw [← dual_project b hM, project_smul, hx, hv, smul_smul, hwz]
    funext i
    exact mul_left_cancel₀ hr (congrFun h i)
  have hxeig : (M.map Complex.ofReal).mulVec x = z • x := by
    apply eq_of_project_mean hπ hproj
    rw [mean_mulVec hπ, dotProduct_smul, hmean, smul_zero]
  refine ⟨z, (spectrum_iff_vector _ _).mpr ⟨x, hxeig, hx0⟩, ?_, hwz⟩
  intro h
  rw [h, one_smul] at hxeig
  exact hx0 ((fixed_constant hM hp hπ hxeig).trans (funext fun _ => hmean))

private theorem norm_scale_sq (b : ℕ) (z : ℂ) :
    ‖(Real.sqrt b : ℂ) * z‖ ^ 2 = (b : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem reduced_spectrum {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hp : Primitive M) (hπ : Stationary M π) :
    (Below b M → spectralBound (dual b M)) ∧
    (AtBoundary b M → Critical (dual b M)) := by
  constructor
  · intro hbelow w hw
    obtain ⟨z, hz, hz1, rfl⟩ := lift_eigenvalue (by omega) hM hp hπ hw
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_scale_sq]
    exact hbelow z hz hz1
  · rintro ⟨z, hz, hz1, heq⟩
    refine ⟨_, project_eigenvalue b hM hz hz1, ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_scale_sq, heq, one_pow]

end CriticalCensus
