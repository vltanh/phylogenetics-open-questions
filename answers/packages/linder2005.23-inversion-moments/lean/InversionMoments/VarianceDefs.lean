module

public import InversionMoments.EditDefs

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


noncomputable section

def avgStep {n L : ℕ} (eta : Fin L → ℝ) (f : Order n → ℝ) (X : Order n) :=
  if exposure eta = 0 then f X else
    ∑ e : Fin n × Fin L, eventProbability eta e * f (invert e.1 (e.2.val+1) X)

def avgCount {n L : ℕ} (eta : Fin L → ℝ) (f : Order n → ℝ) : ℕ → Order n → ℝ
  | 0 => f
  | m+1 => avgStep eta (avgCount eta f m)

def edgeAvg {n L : ℕ} (eta : Fin L → ℝ) (f : Order n → ℝ) (X : Order n) :=
  ∑' m : ℕ, poissonMass (n * exposure eta) m * avgCount eta f m X

def pathAvg {n L : ℕ} (f : Order n → ℝ) : List (Fin L → ℝ) → Order n → ℝ
  | [] => f
  | eta::tail => edgeAvg eta (pathAvg f tail)

def squaredMean {n L : ℕ} (k : ℕ) (left right : List (Fin L → ℝ)) (X : Order n) :=
  pathAvg (fun Y => pathAvg (fun Z => ‖moment k Y Z‖^2) right X) left X

def squaredLengths {L : ℕ} (eta : Fin L → ℝ) : ℝ :=
  ∑ j : Fin L, eta j * ((j.val + 1 : ℕ) : ℝ)^2

end
end InversionMoments
