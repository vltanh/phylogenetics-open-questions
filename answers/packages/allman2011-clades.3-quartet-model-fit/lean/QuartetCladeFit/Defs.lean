import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace QuartetCladeFit

abbrev Taxon := Fin 4
abbrev Clade := { s : Finset Taxon // 2 ≤ s.card ∧ s.card ≤ 3 }
abbrev CladeVector := Clade → ℝ

inductive Shape where
  | caterpillar
  | balanced
  deriving DecidableEq, Fintype

abbrev Topology := Shape × Equiv.Perm Taxon

def rawClade (k : Fin 10) : Finset Taxon :=
  match k.val with
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}
  | 3 => {1, 2}
  | 4 => {1, 3}
  | 5 => {2, 3}
  | 6 => {0, 1, 2}
  | 7 => {0, 1, 3}
  | 8 => {0, 2, 3}
  | _ => {1, 2, 3}

def labelledClade (T : Topology) (k : Fin 10) : Finset Taxon :=
  (rawClade k).map T.2.toEmbedding

def treeClades (T : Topology) : Finset (Finset Taxon) :=
  {labelledClade T 0,
    labelledClade T (if T.1 = .caterpillar then 6 else 5)}

/-- Full Table A1 in the coordinate order AB, AC, AD, BC, BD, CD, ABC, ABD, ACD, BCD. -/
noncomputable def entry (shape : Shape) (x y : ℝ) (k : Fin 10) : ℝ :=
  match shape with
  | .caterpillar =>
    match k.val with
    | 0 => 1 - 2*x/3 - x*y^3/9
    | 1 | 3 => x/3 - x*y^3/9
    | 2 | 4 => x*y/6 + x*y^3/18
    | 5 => y/3 - x*y/6 + x*y^3/18
    | 6 => 1 - 2*y/3 - x*y/3 + x*y^3/6
    | 7 => y/3 - x*y/6
    | _ => x*y/6
  | .balanced =>
    match k.val with
    | 0 => 1 - 2*x/3 - x*y/9
    | 5 => 1 - 2*y/3 - x*y/9
    | 6 | 7 => y/3 - x*y/6
    | 8 | 9 => x/3 - x*y/6
    | _ => 2*x*y/9

noncomputable def model (T : Topology) (x y : ℝ) : CladeVector :=
  fun c => ∑ k : Fin 10, if labelledClade T k = c.val then entry T.1 x y k else 0

noncomputable def readClade (T : Topology) (p : CladeVector) (k : Fin 10) : ℝ :=
  if h : 2 ≤ (labelledClade T k).card ∧ (labelledClade T k).card ≤ 3
  then p ⟨labelledClade T k, h⟩ else 0

noncomputable def affine (T : Topology) (p : CladeVector) : ℝ × ℝ :=
  let f := readClade T p
  if T.1 = .caterpillar then (1 - f 0 + f 1, 3 * (f 7 + f 8))
  else ((3/2) * (1 - f 0 - f 1/2), (3/2) * (1 - f 5 - f 1/2))

def closedSquare (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1

structure Fit where
  topology : Topology
  x : ℝ
  y : ℝ

noncomputable def fittedLaw (fit : Fit) : CladeVector :=
  model fit.topology fit.x fit.y

noncomputable def residual (p q : CladeVector) : ℝ :=
  ‖p - q‖

def NearFit (z : CladeVector) (tolerance : ℝ) (fit : Fit) : Prop :=
  closedSquare fit.x fit.y ∧
    ∀ T u v, closedSquare u v →
      residual z (fittedLaw fit) ≤ residual z (model T u v) + tolerance

noncomputable def starGap (x y : ℝ) : ℝ :=
  min ((1-x)*(1+y/3)) ((1-y)*(1+x/3))

noncomputable def caterpillarGap (x y : ℝ) : ℝ :=
  min (1-x) ((1-y)*(1-x*y*(1+y)/6)) / 2

def Separates (T : Topology) (p : CladeVector) (margin : ℝ) : Prop :=
  ∀ V u v, treeClades V ≠ treeClades T → closedSquare u v →
    margin ≤ residual p (model V u v)

abbrev Sample (m : ℕ) := Fin m → Topology

noncomputable def indicator (T : Topology) (c : Clade) : ℝ :=
  if c.val ∈ treeClades T then 1 else 0

def IsLaw (weight : Topology → ℝ) : Prop :=
  (∀ T, 0 ≤ weight T) ∧ ∑ T, weight T = 1

noncomputable def means (weight : Topology → ℝ) : CladeVector :=
  fun c => ∑ T, weight T * indicator T c

noncomputable def empirical {m : ℕ} (sample : Sample m) : CladeVector :=
  fun c => (∑ i, indicator (sample i) c) / (m : ℝ)

noncomputable def iidProb {m : ℕ} (weight : Topology → ℝ) (event : Sample m → Prop) : ℝ := by
  classical
  exact ∑ sample : Sample m, if event sample then ∏ i, weight (sample i) else 0

def Compatible (a b : Finset Taxon) : Prop :=
  a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def SortedAll (p : CladeVector) (order : List Clade) : Prop :=
  order.Nodup ∧ (∀ c, c ∈ order) ∧ order.Pairwise (fun a b => p b ≤ p a)

noncomputable def greedy (order : List Clade) : Finset (Finset Taxon) := by
  classical
  exact order.foldl (fun selected candidate =>
    if ∀ old ∈ selected, Compatible candidate.val old
    then insert candidate.val selected else selected) ∅

end QuartetCladeFit
