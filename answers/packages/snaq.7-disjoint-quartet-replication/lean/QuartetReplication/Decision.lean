module

public import Mathlib

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

noncomputable def reportMass (p : Ω → ℝ) (Y : I → Ω → K) (i : I) (x : K) : ℝ :=
  ∑ ω, p ω * (if Y i ω = x then 1 else 0)

noncomputable def contrast (w : I → ℝ) (Y : I → Ω → K)
    (q r : I → K → ℝ) (ω : Ω) : ℝ :=
  ∑ i, w i * log (q i (Y i ω) / r i (Y i ω))

noncomputable def logCapital (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (r : I → K → ℝ) : List Ω → ℝ
  | [] => 0
  | ω :: h => logCapital w Y q r h + contrast w Y (q h) r ω

noncomputable def crossingMass (law : List Ω → Ω → ℝ)
    (flag : List Ω → Bool) : ℕ → List Ω → ℝ
  | 0, h => if flag h then 1 else 0
  | n+1, h => if flag h then 1 else ∑ ω, law h ω * crossingMass law flag n (ω :: h)

noncomputable def fitScore (w : I → ℝ) (Y : I → Ω → K)
    (r : I → K → ℝ) : List Ω → ℝ
  | [] => 0
  | ω :: h => fitScore w Y r h + ∑ i, w i * log (r i (Y i ω))

noncomputable def predictionScore (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) : List Ω → ℝ
  | [] => 0
  | ω :: h => predictionScore w Y q h + ∑ i, w i * log (q h i (Y i ω))

noncomputable def selectRank (cap : ℕ) (accept : ℕ → Prop) : ℕ := by
  classical
  exact ((range (cap + 1)).filter accept ∪ {cap + 1}).min' ⟨cap+1, by simp⟩

def accepted (family : ℕ → (I → K → ℝ) → Prop) (w : I → ℝ) (Y : I → Ω → K)
    (q : List Ω → I → K → ℝ) (b : ℝ) (h : List Ω) (d : ℕ) : Prop :=
  ∃ r, family d r ∧ predictionScore w Y q h - fitScore w Y r h < b

noncomputable def excessFlag (family : ℕ → (I → K → ℝ) → Prop) (cap d : ℕ)
    (w : I → ℝ) (Y : I → Ω → K) (q : List Ω → I → K → ℝ)
    (b : ℝ) (h : List Ω) : Bool :=
  decide (d < selectRank cap (accepted family w Y q b h))

noncomputable def tally (Y : I → Ω → K) (i : I) (x : K) : List Ω → ℝ
  | [] => 0
  | ω :: h => tally Y i x h + if Y i ω = x then 1 else 0

end QuartetReplication
