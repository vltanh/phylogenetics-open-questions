import Mathlib

/-! Independent challenge: only listed theorem proofs are holes. -/

-- BEGIN SHARED DEFINITIONS
/-! Exact source-model definitions for balanced-transversion invariant counting.
The observable order is E,V,R,Y; nucleotide order is A,G,C,T.
Source-reviewed proof draft. No Lean compilation is claimed. -/

noncomputable section
open scoped BigOperators

namespace TransversionCount

abbrev Letter := Fin 4
abbrev Vec := Letter → ℝ
abbrev Params := Fin 6 → ℝ
abbrev Matrix4 := Matrix Letter Letter ℝ

def unit (i : Letter) : Vec := Pi.single i 1

def toStates (x : Vec) : Vec :=
  ![x 0 + x 1 + x 2, x 0 + x 1 - x 2,
    x 0 - x 1 + x 3, x 0 - x 1 - x 3]

def fromStates (x : Vec) : Vec :=
  ![(x 0+x 1+x 2+x 3)/4, (x 0+x 1-x 2-x 3)/4,
    (x 0-x 1)/2, (x 2-x 3)/2]

def productVec (x y : Vec) : Vec :=
  ![x 0*y 0+x 1*y 1+(x 2*y 2+x 3*y 3)/2,
    x 0*y 1+x 1*y 0+(x 2*y 2-x 3*y 3)/2,
    x 0*y 2+x 2*y 0+x 1*y 2+x 2*y 1,
    x 0*y 3+x 3*y 0-x 1*y 3-x 3*y 1]

def multiply : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec where
  toFun x := {
    toFun := productVec x
    map_add' := by intro y z; ext i; fin_cases i <;> simp [productVec] <;> ring
    map_smul' := by intro c y; ext i; fin_cases i <;> simp [productVec] <;> ring }
  map_add' := by intro x y; ext z i; fin_cases i <;> simp [productVec] <;> ring
  map_smul' := by intro c x; ext y i; fin_cases i <;> simp [productVec] <;> ring

def operator (p : Params) : Vec →ₗ[ℝ] Vec where
  toFun x := ![x 0+p 0*x 1, p 1*x 1, p 2*x 1+p 4*x 2, p 3*x 1+p 5*x 3]
  map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intro c x; ext i; fin_cases i <;> simp <;> ring

def sourceMatrix (p : Params) : Matrix4 :=
  fun i j => toStates (operator p (fromStates (unit j))) i

/-- The literal six-parameter, semigroup-closed balanced-transversion constraints. -/
def Balanced (M : Matrix4) : Prop :=
  (∀ i, ∑ j, M i j = 1) ∧
  M 0 2 = M 0 3 ∧ M 1 2 = M 1 3 ∧ M 2 0 = M 2 1 ∧ M 3 0 = M 3 1 ∧
  M 0 1 + M 0 2 = M 1 0 + M 1 2 ∧
  M 2 0 + M 2 3 = M 3 0 + M 3 2

def Strict (p : Params) : Prop := ∀ i j, 0 < sourceMatrix p i j

def paramsOf (M : Matrix4) : Params :=
  let v : Vec := fun i => M i 0 + M i 1 - M i 2 - M i 3
  ![(fromStates v) 0, (fromStates v) 1, (fromStates v) 2, (fromStates v) 3,
    M 0 0-M 0 1, M 2 2-M 2 3]

def input : Fin 7 → Letter := ![0,1,1,1,1,2,3]
def output : Fin 7 → Letter := ![0,0,1,2,3,2,3]

def elementary (j : Fin 7) : Vec →ₗ[ℝ] Vec where
  toFun x := x (input j) • unit (output j)
  map_add' := by intro x y; simp [add_smul]
  map_smul' := by intro c x; simp [mul_smul]

def operatorWeights (p : Params) : Fin 7 → ℝ := ![1,p 0,p 1,p 2,p 3,p 4,p 5]

def frameParams : Fin 7 → Params :=
  ![0, (1/4 : ℝ) • Pi.single 0 1, (1/4 : ℝ) • Pi.single 1 1,
    (1/4 : ℝ) • Pi.single 2 1, (1/4 : ℝ) • Pi.single 3 1,
    (1/4 : ℝ) • Pi.single 4 1, (1/4 : ℝ) • Pi.single 5 1]

def positiveFrame (j : Fin 7) : Vec →ₗ[ℝ] Vec := operator (frameParams j)

def frameWeights (i j : Fin 7) : ℝ :=
  if i = 0 then (if j = 0 then 1 else 0)
  else (if j = i then 4 else 0) - (if j = 0 then 4 else 0)

def fixedStem : Params := ![0,1/2,0,0,1/2,1/2]

def multiplicationCoefficient (a b c : Letter) : ℝ := productVec (unit a) (unit b) c

inductive Tree where
  | leaf
  | fork (left right : Tree)
  deriving DecidableEq, Repr

namespace Tree

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

def Word : Tree → Type
  | .leaf => Letter
  | .fork l r => l.Word × r.Word

instance wordFintype (t : Tree) : Fintype t.Word := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype Letter)
  | fork l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (Fintype (l.Word × r.Word))

instance wordDecidableEq (t : Tree) : DecidableEq t.Word := by
  induction t with
  | leaf => exact inferInstanceAs (DecidableEq Letter)
  | fork l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (DecidableEq (l.Word × r.Word))

/-- Each node includes its incoming stem; the root stem is absorbed into the
arbitrary root distribution and introduces no extra model restriction. -/
def Decor (A : Type*) : Tree → Type _
  | .leaf => A
  | .fork l r => A × l.Decor A × r.Decor A

instance decorFintype {A : Type*} [Fintype A] (t : Tree) : Fintype (t.Decor A) := by
  induction t with
  | leaf => exact inferInstanceAs (Fintype A)
  | fork l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (Fintype (A × l.Decor A × r.Decor A))

instance decorDecidableEq {A : Type*} [DecidableEq A] (t : Tree) : DecidableEq (t.Decor A) := by
  induction t with
  | leaf => exact inferInstanceAs (DecidableEq A)
  | fork l r il ir =>
      letI := il
      letI := ir
      exact inferInstanceAs (DecidableEq (A × l.Decor A × r.Decor A))

def rootLabel {A : Type*} : (t : Tree) → t.Decor A → A
  | .leaf, d => d
  | .fork _ _, d => d.1

def setRoot {A : Type*} (a : A) : (t : Tree) → t.Decor A → t.Decor A
  | .leaf, _ => a
  | .fork _ _, d => (a,d.2)

def allLabels {A : Type*} (P : A → Prop) : (t : Tree) → t.Decor A → Prop
  | .leaf, d => P d
  | .fork l r, d => P d.1 ∧ l.allLabels P d.2.1 ∧ r.allLabels P d.2.2

def mapDecor {A B : Type*} (f : A → B) : (t : Tree) → t.Decor A → t.Decor B
  | .leaf, d => f d
  | .fork l r, d => (f d.1,l.mapDecor f d.2.1,r.mapDecor f d.2.2)

/-- Felsenstein's backward conditional moment recursion, in the displayed basis. -/
def run {A : Type*} (op : A → Vec →ₗ[ℝ] Vec) :
    (t : Tree) → t.Decor A → t.Word → Vec
  | .leaf, d, w => op d (unit w)
  | .fork l r, d, w => op d.1 (multiply (l.run op d.2.1 w.1) (r.run op d.2.2 w.2))

/-- Ordinary rooted-tree recursion; the decoration at the root is ignored. -/
def runUnstem {A : Type*} (op : A → Vec →ₗ[ℝ] Vec) :
    (t : Tree) → t.Decor A → t.Word → Vec
  | .leaf, _, w => unit w
  | .fork l r, d, w => multiply (l.run op d.2.1 w.1) (r.run op d.2.2 w.2)

def networkWeight {A B : Type*} (weight : A → B → ℝ) :
    (t : Tree) → t.Decor A → t.Decor B → ℝ
  | .leaf, d, e => weight d e
  | .fork l r, d, e => weight d.1 e.1 *
      l.networkWeight weight d.2.1 e.2.1 * r.networkWeight weight d.2.2 e.2.2

def selectedWord : (t : Tree) → t.Decor (Fin 7) → t.Word
  | .leaf, d => input d
  | .fork l r, d => (l.selectedWord d.2.1,r.selectedWord d.2.2)

def amplitude : (t : Tree) → t.Decor (Fin 7) → t.Word → ℝ
  | .leaf, d, w => if input d = w then 1 else 0
  | .fork l r, d, w => l.amplitude d.2.1 w.1 * r.amplitude d.2.2 w.2 *
      multiplicationCoefficient (output (l.rootLabel d.2.1))
        (output (r.rootLabel d.2.2)) (input d.1)

def relation {A : Type*} (op : A → Vec →ₗ[ℝ] Vec) (t : Tree)
    (v : t.Word → ℝ) (d : t.Decor A) : Vec := ∑ w, v w • t.run op d w

/-- The actual source-model invariant condition: every strictly positive source
edge matrix, every leaf pattern, and every root state. -/
def SourceInvariant (t : Tree) (v : t.Word → ℝ) : Prop :=
  ∀ d : t.Decor Params, t.allLabels Strict d → t.relation operator v d = 0

def OrdinaryInvariant (t : Tree) (v : t.Word → ℝ) : Prop :=
  ∀ d : t.Decor Params, t.allLabels Strict d →
    (∑ w, v w • t.runUnstem operator d w) = 0

def InvariantSpace (t : Tree) : Submodule ℝ (t.Word → ℝ) where
  carrier := {v | ∀ d : t.Decor (Fin 7), t.relation elementary v d = 0}
  zero_mem' := by intro d; simp [relation]
  add_mem' := by
    intro v w hv hw d
    simp only [relation, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (hv d) (hw d)).trans (zero_add 0)
  smul_mem' := by
    intro c v hv d
    simp only [relation, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [hv d, smul_zero]

end Tree

inductive Kind where
  | zero | e | r | y | full
  deriving DecidableEq, Fintype, Repr

namespace Kind

def merge : Kind → Kind → Kind
  | .zero, _ => .zero
  | _, .zero => .zero
  | .e, b => b
  | a, .e => a
  | .r, .y => .zero
  | .y, .r => .zero
  | _, _ => .full

def supports : Kind → Letter → Prop
  | .zero, _ => False
  | .e, a => a = 0
  | .r, a => a = 2
  | .y, a => a = 3
  | .full, _ => True

instance (k : Kind) (a : Letter) : Decidable (k.supports a) := by
  cases k <;> simp [supports] <;> infer_instance

end Kind

namespace Tree

def state : (t : Tree) → t.Word → Kind
  | .leaf, w => ![Kind.e,Kind.full,Kind.r,Kind.y] w
  | .fork l r, w => Kind.merge (l.state w.1) (r.state w.2)

def zeroWords (t : Tree) := {w : t.Word // t.state w = .zero}
instance (t : Tree) : Fintype t.zeroWords := inferInstanceAs
  (Fintype {w : t.Word // t.state w = .zero})

def stateCount (t : Tree) (k : Kind) : ℕ := ∑ w : t.Word, if t.state w = k then 1 else 0

def survivors (t : Tree) : ℕ :=
  t.stateCount .e + t.stateCount .r + t.stateCount .y + t.stateCount .full

def recursiveSurvivors : Tree → ℕ
  | .leaf => 4
  | .fork l r => l.recursiveSurvivors * r.recursiveSurvivors - 2*l.leaves*r.leaves

def merges : Tree → ℕ
  | .leaf => 0
  | .fork l r => 1 + l.merges + r.merges

def Caterpillar : Tree → Prop
  | .leaf => True
  | .fork .leaf r => Caterpillar r
  | .fork l .leaf => Caterpillar l
  | .fork (.fork _ _) (.fork _ _) => False

def comb : ℕ → Tree
  | 0 => .leaf
  | n+1 => .fork .leaf (comb n)

/-- Tensor observable evaluated at an ordinary nucleotide pattern. -/
def observation : (t : Tree) → t.Word → t.Word → ℝ
  | .leaf, w, x => toStates (unit w) x
  | .fork l r, w, x => l.observation w.1 x.1 * r.observation w.2 x.2

def inverseObservation : (t : Tree) → t.Word → t.Word → ℝ
  | .leaf, x, w => fromStates (unit x) w
  | .fork l r, x, w => l.inverseObservation x.1 w.1 * r.inverseObservation x.2 w.2

def observableMap (t : Tree) : (t.Word → ℝ) →ₗ[ℝ] (t.Word → ℝ) where
  toFun v x := ∑ w, v w * t.observation w x
  map_add' := by
    intro v z; ext x
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v; ext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

def inverseObservableMap (t : Tree) : (t.Word → ℝ) →ₗ[ℝ] (t.Word → ℝ) where
  toFun f w := ∑ x, f x * t.inverseObservation x w
  map_add' := by
    intro f g; ext w
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c f; ext w
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Literal conditional nucleotide-pattern probabilities, including a root stem. -/
def patternRun : (t : Tree) → t.Decor Params → t.Word → Vec
  | .leaf, d, x => fun i => sourceMatrix d i x
  | .fork l r, d, x => fun i => ∑ j, sourceMatrix d.1 i j *
      (l.patternRun d.2.1 x.1 j * r.patternRun d.2.2 x.2 j)

/-- Literal ordinary rooted-tree probability recursion; the root label is ignored. -/
def patternUnstem : (t : Tree) → t.Decor Params → t.Word → Vec
  | .leaf, _, x => unit x
  | .fork l r, d, x => fun i => l.patternRun d.2.1 x.1 i * r.patternRun d.2.2 x.2 i

def PatternInvariantSpace (t : Tree) : Submodule ℝ (t.Word → ℝ) where
  carrier := {f | ∀ d : t.Decor Params, t.allLabels Strict d → ∀ i : Letter,
    (∑ x, f x * t.patternUnstem d x i) = 0}
  zero_mem' := by intro d hd i; simp
  add_mem' := by
    intro f g hf hg d hd i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hf d hd i, hg d hd i,
      zero_add]
  smul_mem' := by
    intro c f hf d hd i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hf d hd i, mul_zero]

end Tree

def caterpillarSurvivors (n : ℕ) : ℚ := (7*(4:ℚ)^n + 6*n + 2)/9
def growthGap (n : ℕ) : ℚ := (4:ℚ)^n - 3*n - 1

end TransversionCount
-- END SHARED DEFINITIONS

namespace TransversionCountChallenge

open TransversionCount TransversionCount.Tree

theorem source_parameterization (M : Matrix4) :
    Balanced M ↔ ∃ p : Params, sourceMatrix p = M := by
  sorry

theorem positive_interpolation (j : Fin 7) (a b : Letter) :
    (1/8 : ℝ) ≤ sourceMatrix (frameParams j) a b ∧
      sourceMatrix (frameParams j) a b ≤ (3/8 : ℝ) := by
  sorry

theorem elementary_from_positive (i : Fin 7) (x : Vec) :
    elementary i x = ∑ j : Fin 7, frameWeights i j • positiveFrame j x := by
  sorry

theorem source_model_exact (t : Tree) (v : t.Word → ℝ) :
    v ∈ t.InvariantSpace ↔ t.OrdinaryInvariant v := by
  sorry

theorem complete_observable_basis (t : Tree) (v : t.Word → ℝ) :
    t.OrdinaryInvariant v ↔ ∀ w, t.state w ≠ .zero → v w = 0 := by
  sorry

theorem complete_pattern_basis (t : Tree) (f : t.Word → ℝ) :
    f ∈ t.PatternInvariantSpace ↔
      ∀ w, t.state w ≠ .zero → t.inverseObservableMap f w = 0 := by
  sorry

theorem tensor_basis_inverse (t : Tree) (f : t.Word → ℝ) :
    t.observableMap (t.inverseObservableMap f) = f := by
  sorry

theorem count_formula (t : Tree) :
    Module.finrank ℝ t.PatternInvariantSpace = 4^t.leaves - t.recursiveSurvivors := by
  sorry

theorem count_recurrence (l r : Tree) :
    (Tree.fork l r).survivors + 2*l.leaves*r.leaves = l.survivors*r.survivors := by
  sorry

theorem exact_merge_count (t : Tree) : t.merges+1 = t.leaves := by
  sorry

theorem sharp_minimum (t : Tree) :
    (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ≤
      (Module.finrank ℝ t.PatternInvariantSpace:ℚ) := by
  sorry

theorem sharp_equality (t : Tree) :
    (Module.finrank ℝ t.PatternInvariantSpace:ℚ) =
      (2*(4:ℚ)^t.leaves - 6*t.leaves - 2)/9 ↔ t.Caterpillar := by
  sorry

theorem caterpillar_attainment (n : ℕ) :
    (Module.finrank ℝ (comb n).PatternInvariantSpace:ℚ) =
      (2*(4:ℚ)^(n+1)-6*(n+1)-2)/9 := by
  sorry

theorem source_iff_ordinary (t : Tree) (v : t.Word → ℝ) :
    t.SourceInvariant v ↔ t.OrdinaryInvariant v := by
  sorry

theorem conditional_iff_root_distributions (q : Vec) :
    (∀ i, q i = 0) ↔ ∀ p : Vec, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ i, p i * q i) = 0 := by
  sorry

theorem inverseObservableMap_observableMap (t : Tree) (v : t.Word → ℝ) :
    t.inverseObservableMap (t.observableMap v) = v := by
  sorry

theorem pattern_relation (t : Tree) (v : t.Word → ℝ)
    (d : t.Decor Params) (i : Letter) :
    (∑ x, t.observableMap v x * t.patternUnstem d x i) =
      ∑ w, v w * toStates (t.runUnstem operator d w) i := by
  sorry

theorem pattern_dimension (t : Tree) :
    Module.finrank ℝ t.PatternInvariantSpace = Module.finrank ℝ t.InvariantSpace := by
  sorry

theorem singleton_counts (t : Tree) :
    t.stateCount .e = 1 ∧ t.stateCount .r = t.leaves ∧ t.stateCount .y = t.leaves := by
  sorry

theorem extremal_factorization (a b : ℕ) :
    caterpillarSurvivors (a+b) =
      caterpillarSurvivors a*caterpillarSurvivors b - 2*(a:ℚ)*b +
        (14/81:ℚ)*growthGap a*growthGap b := by
  sorry

theorem growthGap_nonnegative (n : ℕ) : 0 ≤ growthGap n := by
  sorry

theorem growthGap_positive (n : ℕ) (hn : 1 < n) : 0 < growthGap n := by
  sorry

end TransversionCountChallenge
