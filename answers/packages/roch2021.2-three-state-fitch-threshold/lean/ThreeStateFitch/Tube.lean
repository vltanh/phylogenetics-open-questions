import ThreeStateFitch.TubeData
import ThreeStateFitch.DenseEvaluation
import ThreeStateFitch.FrameChecks
import ThreeStateFitch.Model
import ThreeStateFitch.Cone

/-! A finite exact certificate for the real, leaf-generated stochastic orbit.
The certificate bounds the transformed recurrence by exact rational arithmetic. -/
namespace ThreeStateFitch.Tube
noncomputable section

lemma eval_affinePolys (A : QMatrix) (f : Frame) (s : ℝ) (u : Fin 4 → ℝ)
    (i : Fin 4) :
    PolynomialBox.eval (affinePolys A f i) (boxVariables s u)=affine A f s u i := by
  simp [affinePolys,sumFour,PolynomialBox.eval_add,PolynomialBox.eval_scale,
    PolynomialBox.eval_const,PolynomialBox.eval_variable,boxVariables,affine,matVec,add_assoc]

lemma eval_nextPolys (A : QMatrix) (f : Frame) (s : ℝ) (u : Fin 4 → ℝ)
    (i : Fin 4) :
    PolynomialBox.eval (nextPolys A f i) (boxVariables s u)=
      reducedNext ((thetaCenter:ℝ)+(thetaHalfwidth:ℝ)*s) (affine A f s u) i := by
  fin_cases i <;>
    simp [nextPolys,reducedNext,PolynomialBox.eval_add,PolynomialBox.eval_scale,
      PolynomialBox.eval_mul,PolynomialBox.eval_const,PolynomialBox.eval_variable,
      eval_affinePolys,channelPoly] <;> simp [boxVariables] <;> ring

lemma eval_transformedPolys (A B : QMatrix) (f g : Frame)
    (s : ℝ) (u : Fin 4 → ℝ) (i : Fin 4) :
    PolynomialBox.eval (transformedPolys A B f g i) (boxVariables s u)=
      matVec B (residual g s (reducedNext
        ((thetaCenter:ℝ)+(thetaHalfwidth:ℝ)*s) (affine A f s u))) i := by
  simp [transformedPolys,sumFour,PolynomialBox.eval_add,PolynomialBox.eval_scale,
    PolynomialBox.eval_const,PolynomialBox.eval_variable,eval_nextPolys,
    matVec,residual] <;> simp [boxVariables] <;> ring

/-- The rational matrices compose to the identity over the reals. -/
lemma basis_inverse (v : Fin 4 → ℝ) : matVec basis (matVec inverseBasis v)=v := by
  funext i
  fin_cases i <;> norm_num [matVec,basis,inverseBasis] <;> ring

lemma first_frame : frames 0 =
    ⟨![1/3,0,1,0],![0,0,0,0],![0,0,0,0]⟩ := rfl

lemma unpack_frames (i : Fin 117) : unpack (packedFrames i) = frames i := by
  have ext : ∀ f g : Frame, f.center = g.center → f.slope = g.slope →
      f.radius = g.radius → f = g := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h₁ h₂ h₃
    dsimp only at h₁ h₂ h₃
    subst x; subst y; subst z; rfl
  exact ext _ _ (funext fun j => ((row_checked i).1 j).1)
    (funext fun j => ((row_checked i).1 j).2.1)
    (funext fun j => ((row_checked i).1 j).2.2.1)

lemma packed_step (f g : PackedFrame) (j : Fin 4)
    (h : normInt (output f g j) f ≤ scaledLimit g j) :
    PolynomialBox.radiusNorm
      (PolynomialBox.normalize (transformedPolys basis inverseBasis (unpack f) (unpack g) j))
      (boxRadii (unpack f)) ≤ (unpack g).radius j := by
  have he : ∀ x, PolynomialBox.eval
      (transformedPolys basis inverseBasis (unpack f) (unpack g) j) x =
      PolynomialBox.eval (dense (output f g j)) x := by
    intro x
    let u : Fin 4 → ℝ := fun k => x k.succ
    have hx : x = boxVariables (x 0) u := by
      funext k
      fin_cases k <;> rfl
    rw [hx,eval_transformedPolys]
    symm
    fin_cases j
    · exact output_eval0 f g (x 0) u
    · exact output_eval1 f g (x 0) u
    · exact output_eval2 f g (x 0) u
    · exact output_eval3 f g (x 0) u
  rw [PolynomialBox.norm_unique _ _ _ (dense_nodup _) he]
  exact bound_sound _ _ _ _ h

theorem certificate_valid : Certificate basis inverseBasis frames := by
  refine ⟨fun i j => ((row_checked i).1 j).2.2.2, ?_, fun i => (row_checked i).2.2⟩
  intro i j
  rw [← unpack_frames i,← unpack_frames (advance i)]
  exact packed_step _ _ _ ((row_checked i).2.1 j)

lemma step_sound (f g : Frame) (s : ℝ) (u : Fin 4 → ℝ)
    (hs : |s| ≤ 1) (hu : ∀ i, |u i| ≤ (f.radius i:ℝ))
    (hcert : ∀ i, PolynomialBox.radiusNorm
      (PolynomialBox.normalize (transformedPolys basis inverseBasis f g i))
      (boxRadii f) ≤ g.radius i) :
    ∃ v : Fin 4 → ℝ, (∀ i, |v i| ≤ (g.radius i:ℝ)) ∧
      reducedNext ((thetaCenter:ℝ)+(thetaHalfwidth:ℝ)*s) (affine basis f s u)=
        affine basis g s v := by
  let b := reducedNext ((thetaCenter:ℝ)+(thetaHalfwidth:ℝ)*s) (affine basis f s u)
  let v := matVec inverseBasis (residual g s b)
  have hbox : ∀ i, |boxVariables s u i| ≤ (boxRadii f i:ℝ) := by
    intro i
    fin_cases i
    · simpa [boxVariables,boxRadii] using hs
    · simpa [boxVariables,boxRadii] using hu 0
    · simpa [boxVariables,boxRadii] using hu 1
    · simpa [boxVariables,boxRadii] using hu 2
    · simpa [boxVariables,boxRadii] using hu 3
  refine ⟨v,?_,?_⟩
  · intro i
    have h := PolynomialBox.normalized_certificate
      (transformedPolys basis inverseBasis f g i) (boxRadii f) (g.radius i)
      (hcert i) (boxVariables s u) hbox
    rw [eval_transformedPolys] at h
    exact h
  · have hcan := basis_inverse (residual g s b)
    funext i
    change b i=(g.center i:ℝ)+(g.slope i:ℝ)*s+
      matVec basis (matVec inverseBasis (residual g s b)) i
    rw [hcan]
    dsimp [residual]
    ring

lemma lower_product (a b R : ℝ) (hb : |b| ≤ R) : -|a| * R ≤ a*b := by
  have h : |a*b| ≤ |a| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)
  have h' := (abs_le.mp h).1
  linarith

lemma frame_accuracy (A : QMatrix) (f : Frame) (s : ℝ) (u : Fin 4 → ℝ)
    (hs : |s| ≤ 1) (hu : ∀ i, |u i| ≤ (f.radius i:ℝ)) :
    (frameAccuracyLower A f:ℝ) ≤
      1/3+(2*affine A f s u 2+affine A f s u 3)/3 := by
  have ha := lower_product (((2*f.slope 2+f.slope 3):ℚ):ℝ) s 1 hs
  have h0 := lower_product (((2*A 2 0+A 3 0):ℚ):ℝ) (u 0) (f.radius 0:ℝ) (hu 0)
  have h1 := lower_product (((2*A 2 1+A 3 1):ℚ):ℝ) (u 1) (f.radius 1:ℝ) (hu 1)
  have h2 := lower_product (((2*A 2 2+A 3 2):ℚ):ℝ) (u 2) (f.radius 2:ℝ) (hu 2)
  have h3 := lower_product (((2*A 2 3+A 3 3):ℚ):ℝ) (u 3) (f.radius 3:ℝ) (hu 3)
  dsimp [frameAccuracyLower,affine,matVec]
  push_cast at ha h0 h1 h2 h3 ⊢
  nlinarith

lemma reduced_next {θ : ℝ} {m : Message}
    (hn : 3*x m+3*y m+z m=1) :
    reduced (next θ m)=reducedNext θ (reduced m) := by
  have hz : z m=1-3*x m-3*y m := by linarith
  funext i
  fin_cases i <;> simp [reduced,reducedNext,next,x,y,d,e,hz] <;> ring

lemma parameter_representation {θ : ℝ} (hlo : 19/25 ≤ θ) (hhi : θ ≤ 61/80) :
    ∃ s : ℝ, |s| ≤ 1 ∧ θ=(thetaCenter:ℝ)+(thetaHalfwidth:ℝ)*s := by
  refine ⟨800*θ-609,?_,?_⟩
  · apply abs_le.mpr
    constructor <;> linarith
  · norm_num [thetaCenter,thetaHalfwidth]
    ring

/-- The actual normalized five-coordinate trajectory lies in the successive
certified frames. The final frame repeats forever. -/
theorem certified_trajectory {θ s : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hs : |s| ≤ 1)
    (hparam : θ=(thetaCenter:ℝ)+(thetaHalfwidth:ℝ)*s) (n : ℕ) :
    ∃ u : Fin 4 → ℝ,
      (∀ i, |u i| ≤ ((frames (frameIndex n)).radius i:ℝ)) ∧
      reduced (trajectory θ n)=affine basis (frames (frameIndex n)) s u := by
  induction n with
  | zero =>
      refine ⟨fun _ => 0,?_,?_⟩
      · intro i
        fin_cases i <;> simp [frameIndex,first_frame]
      · funext i
        fin_cases i <;>
          norm_num [frameIndex,first_frame,trajectory,reduced,initial,affine,matVec,x,y,d,e]
  | succ n ih =>
      obtain ⟨u,hu,heq⟩ := ih
      obtain ⟨v,hv,hstep⟩ := step_sound
        (frames (frameIndex n)) (frames (advance (frameIndex n))) s u hs hu
        (certificate_valid.2.1 (frameIndex n))
      refine ⟨v,hv,?_⟩
      have hn := (trajectory_good hθ hθ' n).1.2.2.2.2.2
      change reduced (next θ (trajectory θ n))=_
      rw [reduced_next hn,heq,hparam]
      exact hstep

end
end ThreeStateFitch.Tube

namespace ThreeStateFitch
noncomputable section

/-- A uniform explicit advantage on an entire interval below and across the
linear instability boundary, for the actual exact-leaf stochastic experiment. -/
theorem parameter_interval_accuracy {θ : ℝ}
    (hlo : 19/25 ≤ θ) (hhi : θ ≤ 61/80) (n : ℕ) :
    (9/20:ℝ) ≤ accuracy (treeLaw θ n) := by
  obtain ⟨s,hs,hparam⟩ := Tube.parameter_representation hlo hhi
  have hθ : 0 ≤ θ := by linarith
  have hθ' : θ ≤ 1 := by linarith
  obtain ⟨u,hu,heq⟩ := Tube.certified_trajectory hθ hθ' hs hparam n
  have hb := Tube.frame_accuracy Tube.basis (Tube.frames (Tube.frameIndex n)) s u hs hu
  have hcert : (9/20:ℝ) ≤
      (Tube.frameAccuracyLower Tube.basis (Tube.frames (Tube.frameIndex n)):ℝ) := by
    have h := Rat.cast_le (K := ℝ) |>.mpr (Tube.certificate_valid.2.2 (Tube.frameIndex n))
    norm_num at h
    exact h
  have hn := (trajectory_good hθ hθ' n).1.2.2.2.2.2
  rw [treeLaw_eq,accuracy_formula hn]
  have hd := congrFun heq 2
  have he := congrFun heq 3
  simp [Tube.reduced] at hd he
  rw [← hd,← he] at hb
  linarith

end
end ThreeStateFitch
