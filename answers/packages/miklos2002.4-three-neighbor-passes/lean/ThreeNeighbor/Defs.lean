module

public import Mathlib

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThreeNeighbor

inductive PairStep
  | matchCell
  | deletion
  | insertion
  deriving DecidableEq, Repr

structure BranchTable where
  rho : ℝ
  survival : ℝ
  extinct : ℝ

def BranchTable.birth (e : BranchTable) : ℝ :=
  e.rho * e.extinct

def BranchTable.stopAfterDeletion (e : BranchTable) : ℝ :=
  e.extinct / (1 - e.survival)

def BranchTable.nextBirth (e : BranchTable) (s : PairStep) : ℝ :=
  if s = .deletion then 1 - e.stopAfterDeletion else e.birth

def pairStep (e : BranchTable) (source target : PairStep) : ℝ :=
  let b := e.nextBirth source
  match target with
  | .matchCell => (1 - b) * e.rho * e.survival
  | .deletion => (1 - b) * e.rho * (1 - e.survival)
  | .insertion => b

def pairStop (e : BranchTable) (source : PairStep) : ℝ :=
  (1 - e.nextBirth source) * (1 - e.rho)

def transitionProduct (e : BranchTable) : PairStep → List PairStep → ℝ
  | _, [] => 1
  | previous, next :: rest => pairStep e previous next * transitionProduct e next rest

def gapWeight (e : BranchTable) (gap : List PairStep) : ℝ :=
  transitionProduct e .matchCell gap * (1 - e.nextBirth (gap.getLastD .matchCell))

def mirror : PairStep → PairStep
  | .matchCell => .matchCell
  | .deletion => .insertion
  | .insertion => .deletion

def daggerFrom (pendingReversedGap : List PairStep) : List PairStep → List PairStep
  | [] => pendingReversedGap.map mirror
  | .matchCell :: rest =>
      pendingReversedGap.map mirror ++ (.matchCell :: daggerFrom [] rest)
  | .deletion :: rest => daggerFrom (.deletion :: pendingReversedGap) rest
  | .insertion :: rest => daggerFrom (.insertion :: pendingReversedGap) rest

def dagger (path : List PairStep) : List PairStep := daggerFrom [] path

def compatible {A : Type} (x y : List A) (path : List PairStep) : Prop :=
  (path.filter (· != .insertion)).length = x.length ∧
  (path.filter (· != .deletion)).length = y.length

def pairWeightFrom {A : Type} (e : BranchTable) (pi : A → ℝ) (subst : A → A → ℝ) :
    List PairStep → PairStep → List A → List A → ℝ
  | [], previous, [], [] => pairStop e previous
  | .matchCell :: path, previous, x :: xs, y :: ys =>
      pairStep e previous .matchCell * (pi x * subst x y) *
        pairWeightFrom e pi subst path .matchCell xs ys
  | .deletion :: path, previous, x :: xs, ys =>
      pairStep e previous .deletion * pi x * pairWeightFrom e pi subst path .deletion xs ys
  | .insertion :: path, previous, xs, y :: ys =>
      pairStep e previous .insertion * pi y * pairWeightFrom e pi subst path .insertion xs ys
  | _, _, _, _ => 0

def pairWeight {A : Type} (e : BranchTable) (pi : A → ℝ) (subst : A → A → ℝ)
    (x y : List A) (path : List PairStep) : ℝ :=
  pairWeightFrom e pi subst path .insertion x y

def stationary {A : Type} (rho : ℝ) (pi : A → ℝ) (x : List A) : ℝ :=
  (1 - rho) * rho ^ x.length * (x.map pi).prod

def conditional {A : Type} (e : BranchTable) (pi : A → ℝ) (subst : A → A → ℝ)
    (x y : List A) (path : List PairStep) : ℝ :=
  pairWeight e pi subst x y path / stationary e.rho pi x

abbrev Mask := Fin 3 → Bool

inductive StarState
  | matchCol (rows : Mask)
  | insertCol (rows : Mask)

def silentState : StarState := .matchCol (fun _ => false)

def StarState.active : StarState → Mask
  | .matchCol _ => fun _ => true
  | .insertCol rows => rows

def starBirth (branch : Fin 3 → BranchTable) (state : StarState) (i : Fin 3) : ℝ :=
  match state with
  | .matchCol rows =>
      if rows i then (branch i).birth else 1 - (branch i).stopAfterDeletion
  | .insertCol _ => (branch i).birth

def starEndFamily (branch : Fin 3 → BranchTable) (state : StarState) : ℝ :=
  ∏ i, if state.active i then 1 - starBirth branch state i else 1

def starAdvanceCenter (rho : ℝ) (branch : Fin 3 → BranchTable)
    (source : StarState) (rows : Mask) : ℝ :=
  starEndFamily branch source * rho *
    ∏ i, if rows i then (branch i).survival else 1 - (branch i).survival

def starAdvanceNewborn (branch : Fin 3 → BranchTable) (source : StarState) (rows : Mask) : ℝ :=
  ∏ i, if source.active i then
    (if rows i then starBirth branch source i else 1 - starBirth branch source i)
  else if rows i then 0 else 1

def starTermination (rho : ℝ) (branch : Fin 3 → BranchTable) (source : StarState) : ℝ :=
  starEndFamily branch source * (1 - rho)

def silentCandidate (direct enter loop leave : ℝ) : Option ℕ → ℝ
  | none => direct
  | some repeats => enter * loop ^ repeats * leave

end ThreeNeighbor
