module

public import ConfidenceNetworks.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {m r : ℕ} {A : Type*}

def base {n : ℕ} (h : 0 < n) : Fin n := ⟨0, h⟩

def peers (n : ℕ) := univ.filter (fun b : Fin n => b.val ≠ 0)

def orderValue (x : Fin n → ℝ) (k : ℕ) :=
  sInf {q : ℝ | k ≤ ((peers n).filter fun b => x b ≤ q).card}

def cut (x : Fin n → ℝ) (k : ℕ) := if k = 0 then 0 else orderValue x k

def peak (S : Finset (Fin p)) (x : Fin p → ℝ) : ℝ := sSup (x '' (S : Set (Fin p)))

def blocks (e : Fin m × Fin r ↪ Fin n) (x : Fin n → A) (i : Fin m) (j : Fin r) :=
  x (e (i,j))

def arrange (m r : ℕ) (h : m * r ≤ n) : Fin m × Fin r ↪ Fin n where
  toFun k := Fin.castLE h (finProdFinEquiv k)
  inj' _ _ he := finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val n) he))

def lengthScale (x : Fin (r+1) → ℝ) : ℝ := Real.sqrt (∑ d ∈ peers (r+1), (x d)^2)

def pivot (x : Fin (r+1) → ℝ) : ℝ := |x 0| / lengthScale x

abbrev reference (r : ℕ) := Measure.pi (fun _ : Fin (r+1) => gaussianReal 0 1)

def student (r : ℕ) : Measure ℝ := (reference r).map pivot

def studentScores (Z : Readings (r+1) p) (j : Fin p) : ℝ := pivot (fun d => Z d j)

def grouped (e : Fin m × Fin (r+1) ↪ Fin n) (Z : Readings n p) : Readings m p :=
  fun i => studentScores (blocks e Z i)

def groupedCovers (hm : 0 < m) (e : Fin m × Fin (r+1) ↪ Fin n) (W : Readings n p)
    (θ : Fin p → ℝ) (w : Fin n → ℝ) (S : Finset (Fin p)) (k : Fin (m+1)) (j : Fin p) : Prop :=
  let Z := gaussianRows W (fun _ => 0) w
  let d := lengthScale (fun t => blocks e Z (base hm) t j)
  let q := cut (fun b => peak S (grouped e Z b)) k.val
  0 ≤ θ j ∧ (m ≤ k.val ∨ d = 0 ∨
    (weightedMean W w n j - d * q / Real.sqrt (precision w n) ≤ θ j ∧
     θ j ≤ weightedMean W w n j + d * q / Real.sqrt (precision w n)))

end ConfidenceNetworks
