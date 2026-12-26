import ThreeStateFitch.DenseSound

namespace ThreeStateFitch.Tube

noncomputable section

open PolynomialBox

/- Substituting the exact frame coordinates and collecting like powers
gives the integer coefficient vectors used in the finite checks. -/
set_option maxHeartbeats 5200000 in
theorem output_eval0 (f g : PackedFrame) (s : ℝ) (u : Fin 4 → ℝ) :
    eval (dense (output0 f g)) (boxVariables s u) =
      matVec inverseBasis (residual (unpack g) s (reducedNext
        ((thetaCenter : ℝ) + (thetaHalfwidth : ℝ) * s)
        (affine basis (unpack f) s u))) 0 := by
  rw [eval_dense]
  norm_num [output0,matVec,inverseBasis,residual,unpack,frameDen,coeffDen,
    reducedNext,thetaCenter,thetaHalfwidth,affine,basis]
  ring

set_option maxHeartbeats 5200000 in
theorem output_eval1 (f g : PackedFrame) (s : ℝ) (u : Fin 4 → ℝ) :
    eval (dense (output1 f g)) (boxVariables s u) =
      matVec inverseBasis (residual (unpack g) s (reducedNext
        ((thetaCenter : ℝ) + (thetaHalfwidth : ℝ) * s)
        (affine basis (unpack f) s u))) 1 := by
  rw [eval_dense]
  norm_num [output1,matVec,inverseBasis,residual,unpack,frameDen,coeffDen,
    reducedNext,thetaCenter,thetaHalfwidth,affine,basis]
  ring

set_option maxHeartbeats 5200000 in
theorem output_eval2 (f g : PackedFrame) (s : ℝ) (u : Fin 4 → ℝ) :
    eval (dense (output2 f g)) (boxVariables s u) =
      matVec inverseBasis (residual (unpack g) s (reducedNext
        ((thetaCenter : ℝ) + (thetaHalfwidth : ℝ) * s)
        (affine basis (unpack f) s u))) 2 := by
  rw [eval_dense]
  norm_num [output2,matVec,inverseBasis,residual,unpack,frameDen,coeffDen,
    reducedNext,thetaCenter,thetaHalfwidth,affine,basis]
  ring

set_option maxHeartbeats 5200000 in
theorem output_eval3 (f g : PackedFrame) (s : ℝ) (u : Fin 4 → ℝ) :
    eval (dense (output3 f g)) (boxVariables s u) =
      matVec inverseBasis (residual (unpack g) s (reducedNext
        ((thetaCenter : ℝ) + (thetaHalfwidth : ℝ) * s)
        (affine basis (unpack f) s u))) 3 := by
  rw [eval_dense]
  norm_num [output3,matVec,inverseBasis,residual,unpack,frameDen,coeffDen,
    reducedNext,thetaCenter,thetaHalfwidth,affine,basis]
  ring


end
end ThreeStateFitch.Tube
