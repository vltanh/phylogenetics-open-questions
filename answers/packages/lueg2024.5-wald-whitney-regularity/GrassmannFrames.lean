import MonomialWhitney

noncomputable section
namespace WaldWhitney
open Filter Topology
open scoped Matrix
variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem mv_limit {f : ℕ → Matrix I J ℝ} {m : Matrix I J ℝ}
    {z : ℕ → Coord J} {v : Coord J} (hf : Tendsto f atTop (𝓝 m)) (hz : Tendsto z atTop (𝓝 v)) :
    Tendsto (fun n => f n *ᵥ z n) atTop (𝓝 (m *ᵥ v)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hz)

/-- The frame convergence used in the source's Definition 3.3.1 gives both
sequential plane properties. Invertible changes of frame are absorbed in Aₙ. -/
theorem frame_plane_limit (a : ℕ → Matrix I J ℝ) (m : Matrix I J ℝ)
    (indep : Function.Injective m.mulVecLin) (conv : Tendsto a atTop (𝓝 m)) :
    PlaneLimit (fun n => LinearMap.range (a n).mulVecLin) (LinearMap.range m.mulVecLin) := by
  classical
  have inj : Function.Injective (Matrix.toLin' m) := indep
  obtain ⟨b,bl⟩ := (Matrix.toLin' m).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let B : Matrix J I ℝ := LinearMap.toMatrix' b
  have left : B*m=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    simpa [B] using bl
  let d (n : ℕ) := B*a n
  have dlim : Tendsto d atTop (𝓝 1) := by
    have h : Continuous (fun A : Matrix I J ℝ => B*A) := continuous_const.matrix_mul continuous_id
    simpa only [d,left,Function.comp_def] using h.continuousAt.tendsto.comp conv
  constructor
  · rintro v ⟨c,rfl⟩
    exact ⟨fun n => a n *ᵥ c,fun n => ⟨c,rfl⟩,mv_limit conv tendsto_const_nhds⟩
  · intro z v hz zlim
    choose c hc using hz
    have adj : Tendsto (fun n => (d n).adjugate) atTop (𝓝 1) := by
      simpa [Function.comp_def] using continuous_id.matrix_adjugate.continuousAt.tendsto.comp dlim
    have det : Tendsto (fun n => (d n).det) atTop (𝓝 1) := by
      simpa [Function.comp_def] using continuous_id.matrix_det.continuousAt.tendsto.comp dlim
    have back := mv_limit adj (mv_limit (f:=fun _ => B) tendsto_const_nhds zlim)
    rw [Matrix.one_mulVec] at back
    have coeff : Tendsto c atTop (𝓝 (B *ᵥ v)) := by
      have H := (det.inv₀ one_ne_zero).smul back
      simp only [inv_one,one_smul] at H
      apply H.congr'
      filter_upwards [det.eventually_ne one_ne_zero] with n nonzero
      rw [←hc n,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec (c n) B (a n)]
      change (d n).det⁻¹ • ((d n).adjugate *ᵥ (d n *ᵥ c n))=c n
      rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
        smul_smul,inv_mul_cancel₀ nonzero,one_smul]
    exact ⟨B *ᵥ v,tendsto_nhds_unique (mv_limit conv coeff)
      (zlim.congr' (Eventually.of_forall fun n => (hc n).symm))⟩

/-- Convergence of bases after the allowed changes of basis. -/
def GrassmannLimit (P : ℕ → Submodule ℝ (Coord I)) (Q : Submodule ℝ (Coord I)) : Prop :=
  ∃ (k : ℕ) (a : ℕ → Matrix I (Fin k) ℝ) (m : Matrix I (Fin k) ℝ),
    (∀ n, LinearMap.range (a n).mulVecLin=P n) ∧ LinearMap.range m.mulVecLin=Q ∧
    (∀ n, Function.Injective (a n).mulVecLin) ∧ Function.Injective m.mulVecLin ∧ Tendsto a atTop (𝓝 m)

theorem GrassmannLimit.planeLimit {P : ℕ → Submodule ℝ (Coord I)} {Q : Submodule ℝ (Coord I)}
    (h : GrassmannLimit P Q) : PlaneLimit P Q := by
  obtain ⟨_,a,m,hp,rfl,_,inj,lim⟩ := h
  simpa only [hp] using frame_plane_limit a m inj lim

end WaldWhitney
