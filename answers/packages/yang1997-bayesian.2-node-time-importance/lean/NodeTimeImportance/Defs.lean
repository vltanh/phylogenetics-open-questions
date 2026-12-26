import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal

namespace NodeTimeImportance

abbrev Coordinates (d : ℕ) := Fin d → ℝ

def cube (d : ℕ) : Set (Coordinates d) :=
  {v | ∀ j, v j ∈ Set.Ioo 0 1}

def chamber (d : ℕ) : Set (Coordinates d) :=
  {u | u ∈ cube d ∧ StrictMono u}

noncomputable def ordered {d : ℕ} (v : Coordinates d) : Coordinates d :=
  fun j => ∏ k ∈ Finset.univ.filter (fun k : Fin d => j ≤ k), v k

noncomputable def ratios {d : ℕ} (u : Coordinates d) : Coordinates d :=
  fun j => u j / (if h : j.val + 1 < d then u ⟨j.val + 1, h⟩ else 1)

noncomputable def times {d : ℕ} (quantile : ℝ → ℝ) (v : Coordinates d) : Coordinates d :=
  fun j => quantile (ordered v j)

noncomputable def priorDensity {d : ℕ} (v : Coordinates d) : ℝ :=
  ∏ j : Fin d, (j.val + 1 : ℝ) * (v j) ^ j.val

noncomputable def cubeVolume (d : ℕ) : Measure (Coordinates d) :=
  volume.restrict (cube d)

noncomputable def ratioPrior (d : ℕ) : Measure (Coordinates d) :=
  (cubeVolume d).withDensity (fun v => ENNReal.ofReal (priorDensity v))

noncomputable def uniformOrderLaw (d : ℕ) : Measure (Coordinates d) :=
  (volume.restrict (chamber d)).withDensity (fun _ => ENNReal.ofReal (d.factorial : ℝ))

noncomputable def mix {Ω : Type*} (δ : ℝ) (p g : Ω → ℝ) (x : Ω) : ℝ :=
  δ * p x + (1 - δ) * g x

noncomputable def weight {Ω : Type*} (p L q : Ω → ℝ) (x : Ω) : ℝ :=
  L x * p x / q x

noncomputable def evidence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p L : Ω → ℝ) : ℝ :=
  ∫ x, L x * p x ∂μ

noncomputable def relativeVariation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p L q : Ω → ℝ) : ℝ :=
  (∫ x, (L x * p x)^2 / q x ∂μ) / (evidence μ p L)^2 - 1

def Density {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → ℝ) : Prop :=
  Measurable p ∧ (∀ᵐ x ∂μ, 0 ≤ p x) ∧ Integrable p μ ∧ (∫ x, p x ∂μ) = 1

noncomputable def cumulative {d : ℕ} (a : Coordinates d) (j : Fin d) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin d => k ≤ j), a k

noncomputable def monomial {d : ℕ} (C : ℝ) (a v : Coordinates d) : ℝ :=
  C * ∏ j : Fin d, Real.rpow (ordered v j) (a j)

noncomputable def tiltedDensity {d : ℕ} (a v : Coordinates d) : ℝ :=
  ∏ j : Fin d, ((j.val + 1 : ℝ) + cumulative a j) *
    Real.rpow (v j) ((j.val : ℝ) + cumulative a j)

noncomputable def yuleQuantile (birth u : ℝ) : ℝ :=
  -Real.log (1 - (1 - Real.exp (-birth)) * u) / birth

noncomputable def binaryTransition (rate duration : ℝ) (x y : Bool) : ℝ :=
  (1 + (if x = y then Real.exp (-2 * rate * duration)
          else -Real.exp (-2 * rate * duration))) / 2

noncomputable def cherryTerm (rate age : ℝ) : ℝ :=
  (1 - Real.exp (-4 * rate * age)) / 4

structure RankedTree (d n : ℕ) (V : Type*) [Fintype V] [DecidableEq V] where
  root : V
  tip : Fin n ↪ V
  inner : Fin d ↪ V
  parent : V → V
  rank : V → ℕ
  tip_rank : ∀ i, rank (tip i) = 0
  inner_rank : ∀ i, rank (inner i) = i.val + 1
  root_rank : rank root = d + 1
  exhausts : ∀ v, v = root ∨ v ∈ Set.range tip ∨ v ∈ Set.range inner
  parent_older : ∀ v, v ≠ root → rank v < rank (parent v)
  no_tip_child : ∀ i v, v ≠ root → parent v ≠ tip i
  binary : ∀ v, v ∉ Set.range tip →
    (Finset.univ.filter (fun w => w ≠ root ∧ parent w = v)).card = 2

noncomputable def ages {d n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (tree : RankedTree d n V) (t : Coordinates d) (v : V) : ℝ := by
  classical
  exact if v = tree.root then 1 else
    if h : ∃ i, tree.inner i = v then t (Classical.choose h) else 0

structure Cherries {d n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (tree : RankedTree d n V) (c : ℕ) where
  left : Fin c → Fin n
  right : Fin c → Fin n
  ageRank : Fin c ↪ Fin d
  left_parent : ∀ j, tree.parent (tree.tip (left j)) = tree.inner (ageRank j)
  right_parent : ∀ j, tree.parent (tree.tip (right j)) = tree.inner (ageRank j)
  distinct : ∀ j, left j ≠ right j
  covers : ∀ i, ∃ j, i = left j ∨ i = right j

noncomputable def siteLikelihood {d n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (tree : RankedTree d n V) (rate : ℝ) (t : Coordinates d) (state : Fin n → Bool) : ℝ := by
  classical
  exact ∑ x : V → Bool, if ∀ i, x (tree.tip i) = state i then
    (1 / 2 : ℝ) * ∏ v ∈ Finset.univ.filter (fun v => v ≠ tree.root),
      binaryTransition rate (ages tree t (tree.parent v) - ages tree t v) (x (tree.parent v)) (x v)
    else 0

noncomputable def dataLikelihood {d n N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (tree : RankedTree d n V) (rate : ℝ) (t : Coordinates d) (data : Fin N → Fin n → Bool) : ℝ :=
  ∏ i, siteLikelihood tree rate t (data i)

noncomputable def cherryExponents {d n c : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {tree : RankedTree d n V} (cherries : Cherries tree c) (N : ℕ) : Coordinates d := by
  classical
  exact fun j => if j ∈ Set.range cherries.ageRank then (N : ℝ) else 0

noncomputable def trioSite (rate age : ℝ) (a b outgroup : Bool) : ℝ :=
  ∑ parent : Bool, ∑ root : Bool, (1 / 2 : ℝ) *
    binaryTransition rate (1 - age) root parent * binaryTransition rate 1 root outgroup *
    binaryTransition rate age parent a * binaryTransition rate age parent b

end NodeTimeImportance
