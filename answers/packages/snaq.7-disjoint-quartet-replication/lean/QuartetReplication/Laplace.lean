module

public import QuartetReplication.Decision

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

noncomputable def hits (Y : I → Ω → K) (i : I) (x : K) : List Ω → ℕ
  | [] => 0
  | ω :: h => hits Y i x h + if Y i ω = x then 1 else 0

noncomputable def addOne (Y : I → Ω → Fin 3) (h : List Ω) (i : I) (x : Fin 3) : ℝ :=
  (hits Y i x h + (1 : ℝ)) / (h.length + (3 : ℝ))

noncomputable def regretBound (t : ℕ) : ℝ := log (((t : ℝ) + 2) * (t + 1) / 2)

noncomputable def rowPrediction (Y : I → Ω → Fin 3) (i : I) : List Ω → ℝ
  | [] => 0
  | ω :: h => rowPrediction Y i h + log (addOne Y h i (Y i ω))

end QuartetReplication
