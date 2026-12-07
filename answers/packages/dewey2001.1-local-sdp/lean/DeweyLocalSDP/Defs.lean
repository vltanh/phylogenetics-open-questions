import Mathlib

open scoped BigOperators

namespace DeweyLocalSDP

abbrev Point (n m : ℕ) := Fin n × Fin m
abbrev State (n m : ℕ) := Point n m × ℕ

def Step {n m : ℕ} (u v : Point n m) : Prop :=
  u.1 < v.1 ∧ u.2 < v.2 ∧ (v.1.val = u.1.val + 1 ∨ v.2.val = u.2.val + 1)

structure LocalProblem (n m : ℕ) where
  pair : Point n m → ℝ
  gap : Point n m → Point n m → ℝ
  starts : Finset (Point n m)
  ends : Finset (Point n m)
  minimum : ℕ
  minimum_positive : 0 < minimum
  pair_nonneg : ∀ v, 0 ≤ pair v
  gap_nonneg : ∀ u v, Step u v → 0 ≤ gap u v
  gap_paired : ∀ u v, v.1.val = u.1.val + 1 → v.2.val = u.2.val + 1 → gap u v = 1

def Legal {n m : ℕ} (path : List (Point n m)) : Prop :=
  ∀ i (h : i + 1 < path.length),
    Step (path.get ⟨i, by omega⟩) (path.get ⟨i + 1, h⟩)

noncomputable def pool {n m : ℕ} (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) : Finset (List (Point n m)) := by
  classical
  exact ((Finset.range (min n m + 1)).biUnion fun a =>
    (Finset.univ : Finset (Fin a → Point n m)).image (fun f => List.ofFn f)).filter
      (fun path => path ≠ [] ∧ Legal path ∧
        (∃ u ∈ p.starts, path.head? = some u) ∧
        path.getLast? = some v ∧ min path.length p.minimum = k)

noncomputable def weight {n m : ℕ} (p : LocalProblem n m)
    (path : List (Point n m)) : ℝ :=
  ((path.head?.map p.pair).getD 1) *
    ((path.zip (path.drop 1)).map (fun (u, v) => p.gap u v * p.pair v)).prod

noncomputable def total {n m : ℕ} (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) : ℝ := ∑ path ∈ pool p v k, weight p path

noncomputable def count {n m : ℕ} (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) : ℕ := (pool p v k).card

noncomputable def mean {n m : ℕ} (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) : ℝ := total p v k / (count p v k : ℝ)

def StartOK {n m : ℕ} (p : LocalProblem n m) (v : Point n m) (k : ℕ) : Prop :=
  k = 1 ∧ v ∈ p.starts

noncomputable def bases {n m : ℕ} (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) : ℕ := by
  classical
  exact if StartOK p v k then 1 else 0

noncomputable def predecessorStates {n m : ℕ} (p : LocalProblem n m)
    (v : Point n m) (k : ℕ) : Finset (State n m) := by
  classical
  exact (Finset.univ.product (Finset.Icc 1 p.minimum)).filter
    (fun (u, j) => Step u v ∧ min (j + 1) p.minimum = k)

def BranchOK {n m : ℕ} (p : LocalProblem n m) (v : Point n m) (k : ℕ) :
    Option (State n m) → Prop
  | none => StartOK p v k
  | some (u, j) => (u, j) ∈ predecessorStates p v k ∧ 0 < count p u j

noncomputable def branchMean {n m : ℕ} (p : LocalProblem n m) (v : Point n m) :
    Option (State n m) → ℝ
  | none => p.pair v
  | some (u, j) => p.pair v * p.gap u v * mean p u j

def BestBranch {n m : ℕ} (p : LocalProblem n m) (v : Point n m)
    (k : ℕ) (b : Option (State n m)) : Prop :=
  BranchOK p v k b ∧ ∀ a, BranchOK p v k a → branchMean p v a ≤ branchMean p v b

inductive Trace {n m : ℕ} (p : LocalProblem n m) :
    Point n m → ℕ → List (Point n m) → Prop
  | start {v k} : BestBranch p v k none → Trace p v k [v]
  | extend {u v j k path} :
      Trace p u j path → BestBranch p v k (some (u, j)) → Trace p v k (path ++ [v])

def Eligible {n m : ℕ} (p : LocalProblem n m) (v : Point n m) : Prop :=
  v ∈ p.ends ∧ 0 < count p v p.minimum

def BestEndpoint {n m : ℕ} (p : LocalProblem n m) (v : Point n m) : Prop :=
  Eligible p v ∧ ∀ u, Eligible p u → mean p u p.minimum ≤ mean p v p.minimum

def Accepted {n m : ℕ} (p : LocalProblem n m) (threshold : Option ℝ)
    (v : Point n m) : Prop :=
  Eligible p v ∧ ∀ h, threshold = some h → h < mean p v p.minimum

def LengthKernels {n m : ℕ} (p : LocalProblem n m) (x y : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ x 1 = 0 ∧ y 0 = 0 ∧ y 1 = 0 ∧
  (∀ u v, Step u v → v.1.val > u.1.val + 1 → p.gap u v = x (v.1.val - u.1.val)) ∧
  (∀ u v, Step u v → v.2.val > u.2.val + 1 → p.gap u v = y (v.2.val - u.2.val))

noncomputable def atCell {n m : ℕ} (data : Point n m → ℕ → ℝ)
    (i j k : ℕ) : ℝ :=
  if h : i < n ∧ j < m then data (⟨i, h.1⟩, ⟨j, h.2⟩) k else 0

noncomputable def shiftedSum (kernel input : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 2 i, kernel d * input (i - d)

-- The half-open row splits at which cross-block polynomial products are performed.
def splits : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, a, c =>
    if c ≤ a + 1 then [] else
      let b := (a + c) / 2
      (a, b, c) :: (splits fuel a b ++ splits fuel b c)

noncomputable def blockContribution (kernel input : ℕ → ℝ) (target : ℕ)
    (block : ℕ × ℕ × ℕ) : ℝ :=
  let (a, b, c) := block
  if b ≤ target ∧ target < c then
    ∑ r ∈ Finset.Ico a b, kernel (target - r) * input r
  else 0

end DeweyLocalSDP
