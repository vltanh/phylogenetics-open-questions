module

public import Mathlib

open scoped BigOperators Matrix
open Filter Matrix MeasureTheory ProbabilityTheory
@[expose] public section

namespace YuleOutlier

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving DecidableEq

def leaves : Shape → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def shapesWithin : ℕ → Finset Shape
  | 0 => {.leaf}
  | h + 1 => insert .leaf
      ((shapesWithin h ×ˢ shapesWithin h).image (fun p => .fork p.1 p.2))

def shapes (n : ℕ) : Finset Shape :=
  (shapesWithin n).filter (fun t => leaves t = n)

noncomputable def yuleMass : Shape → ℝ
  | .leaf => 1
  | .fork a b => yuleMass a * yuleMass b / ((leaves a : ℝ) + leaves b - 1)

noncomputable def probability (n : ℕ) (event : Shape → Prop) : ℝ := by
  classical
  exact ∑ t ∈ (shapes n).filter event, yuleMass t

def daughterScore (w : ℕ → ℕ → ℝ) : Shape → ℝ
  | .leaf => 0
  | .fork a b => daughterScore w a + daughterScore w b +
      w (min (leaves a) (leaves b)) (max (leaves a) (leaves b))

def daughterCount (i j : ℕ) : Shape → ℕ
  | .leaf => 0
  | .fork a b =>
      daughterCount i j a + daughterCount i j b +
        if min (leaves a) (leaves b) = i ∧ max (leaves a) (leaves b) = j then 1 else 0

def cladeCount (k : ℕ) : Shape → ℕ
  | .leaf => 0
  | .fork a b =>
      cladeCount k a + cladeCount k b + if leaves a + leaves b = k then 1 else 0

abbrev DaughterIndex (k : ℕ) :=
  {p : Fin (k + 1) × Fin (k + 1) //
    0 < p.1.val ∧ p.1.val ≤ p.2.val ∧ p.1.val + p.2.val ≤ k}

abbrev CladeIndex (k : ℕ) := {m : Fin (k + 1) // 2 ≤ m.val}

def daughterProfile (k : ℕ) (t : Shape) (p : DaughterIndex k) : ℝ :=
  daughterCount p.val.1.val p.val.2.val t

def cladeProfile (k : ℕ) (t : Shape) (m : CladeIndex k) : ℝ :=
  cladeCount m.val.val t

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def mean (n : ℕ) (b : Shape → ι → ℝ) (i : ι) : ℝ :=
  ∑ t ∈ shapes n, yuleMass t * b t i

noncomputable def covariance (n : ℕ) (b : Shape → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j =>
    ∑ t ∈ shapes n, yuleMass t * (b t i - mean n b i) * (b t j - mean n b j)

noncomputable def projected {k : ℕ} (a : Matrix ι (DaughterIndex k) ℝ)
    (t : Shape) : ι → ℝ :=
  a *ᵥ daughterProfile k t

noncomputable def centered (n : ℕ) (b : Shape → ι → ℝ) (t : Shape) (i : ι) : ℝ :=
  b t i - mean n b i

/-- On the covariance image, this linear-system score agrees with the pseudoinverse. -/
def IsSquaredScore (n : ℕ) (b : Shape → ι → ℝ) (t : Shape) (q : ℝ) : Prop :=
  ∃ z : ι → ℝ, covariance n b *ᵥ z = centered n b t ∧
    q = dotProduct (centered n b t) z

noncomputable def chiSquareCDF (r : ℕ) (x : ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin r => gaussianReal 0 1)
     {z : Fin r → ℝ | ∑ i, (z i)^2 ≤ x}).toReal

noncomputable def profileWeight {d : ℕ} (b : Shape → Fin d → ℕ)
    (n : ℕ) (x : Fin d → ℕ) : ℝ :=
  ((n - 1).factorial : ℝ) * probability n (fun t => b t = x)

def realizedProfiles {d : ℕ} (b : Shape → Fin d → ℕ) (n : ℕ) :
    Finset (Fin d → ℕ) :=
  (shapes n).image b

noncomputable def weightedConvolution {d : ℕ} (b : Shape → Fin d → ℕ)
    (r : ℕ → ℕ → Fin d → ℕ) (i j : ℕ) (x : Fin d → ℕ) : ℝ :=
  ∑ u ∈ realizedProfiles b i, ∑ v ∈ realizedProfiles b j,
    if (fun k => u k + v k + r i j k) = x then
      profileWeight b i u * profileWeight b j v
    else 0

noncomputable def upperTail (n : ℕ) (q : Shape → ℝ) (t : Shape) : ℝ :=
  probability n (fun u => q t ≤ q u)

end YuleOutlier
