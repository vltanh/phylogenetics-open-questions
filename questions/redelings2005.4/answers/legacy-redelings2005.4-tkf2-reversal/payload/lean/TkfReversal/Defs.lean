import Mathlib

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

inductive State where
  | paired
  | insert
  | delete
  deriving DecidableEq, Fintype

/-- `true` consumes the second row; `false` consumes the first row. -/
def gapState : Bool → State
  | true => .insert
  | false => .delete

def reverseGap (g : List Bool) : List Bool := g.reverse.map Bool.not

def gapCount (side : Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b = side then 1 else 0) + gapCount side bs

/-- The unique decomposition of a profile into gap blocks and match columns. -/
inductive Profile where
  | final (gap : List Bool)
  | matched (gap : List Bool) (rest : Profile)

def profileWord : Profile → List State
  | .final g => g.map gapState
  | .matched g A => g.map gapState ++ State.paired :: profileWord A

def reverseProfile : Profile → Profile
  | .final g => .final (reverseGap g)
  | .matched g A => .matched (reverseGap g) (reverseProfile A)

def rowLength (side : Bool) : Profile → ℕ
  | .final g => gapCount side g
  | .matched g A => gapCount side g + 1 + rowLength side A

/-- Zero-based matched-position pairs, with arbitrary initial row offsets. -/
def homologyFrom (i j : ℕ) : Profile → List (ℕ × ℕ)
  | .final _ => []
  | .matched g A =>
      (i + gapCount false g, j + gapCount true g) ::
        homologyFrom (i + gapCount false g + 1) (j + gapCount true g + 1) A

def homology (A : Profile) : List (ℕ × ℕ) := homologyFrom 0 0 A

structure Kernel where
  start : State → ℝ
  step : State → State → ℝ
  finish : State → ℝ
  empty : ℝ

def walkWeight (T : State → State → ℝ) (z : State → ℝ) : State → List State → ℝ
  | s, [] => z s
  | s, t :: ts => T s t * walkWeight T z t ts

def wordWeight (K : Kernel) : List State → ℝ
  | [] => K.empty
  | s :: ts => K.start s * walkWeight K.step K.finish s ts

def leftEntry (K : Kernel) (left : Bool) (s : State) : ℝ :=
  if left then K.step .paired s else K.start s

def rightExit (K : Kernel) (right : Bool) (s : State) : ℝ :=
  if right then K.step s .paired else K.finish s

def directWeight (K : Kernel) (left right : Bool) : ℝ :=
  if right then leftEntry K left .paired
  else if left then K.finish .paired else K.empty

def wordWeightFrom (K : Kernel) (left : Bool) : List State → ℝ
  | [] => directWeight K left false
  | s :: ts => leftEntry K left s * walkWeight K.step K.finish s ts

def gapPath (T : Bool → Bool → ℝ) : Bool → List Bool → Bool → ℝ
  | x, [], y => T x y
  | x, z :: zs, y => T x z * gapPath T z zs y

def gapTail (T : Bool → Bool → ℝ) (z : Bool → ℝ) : Bool → List Bool → ℝ
  | x, [] => z x
  | x, y :: ys => T x y * gapTail T z y ys

def scalarGapWeight (d : ℝ) (a z : Bool → ℝ) (T : Bool → Bool → ℝ) :
    List Bool → ℝ
  | [] => d
  | x :: xs => a x * gapTail T z x xs

def gapWeight (K : Kernel) (left right : Bool) (g : List Bool) : ℝ :=
  scalarGapWeight (directWeight K left right)
    (fun b => leftEntry K left (gapState b))
    (fun b => rightExit K right (gapState b))
    (fun a b => K.step (gapState a) (gapState b)) g

def blockWeightFrom (K : Kernel) (left : Bool) : Profile → ℝ
  | .final g => gapWeight K left false g
  | .matched g A => gapWeight K left true g * blockWeightFrom K true A

def profileWeight (K : Kernel) (A : Profile) : ℝ := wordWeight K (profileWord A)

def Balanced (K : Kernel) : Prop :=
  K.step .insert .insert = K.step .delete .delete ∧
  ∀ left right : Bool,
    leftEntry K left .insert * rightExit K right .insert =
      leftEntry K left .delete * rightExit K right .delete

def geometricLift (r : ℝ) (K : Kernel) : Kernel where
  start := K.start
  step := fun s t => (if s = t then r else 0) + (1 - r) * K.step s t
  finish := fun s => (1 - r) * K.finish s
  empty := K.empty

structure Rates where
  insertion : ℝ
  deletion : ℝ
  duration : ℝ
  continuation : ℝ
  insertion_pos : 0 < insertion
  insertion_lt_deletion : insertion < deletion
  duration_nonneg : 0 ≤ duration
  continuation_nonneg : 0 ≤ continuation
  continuation_lt_one : continuation < 1

def rho (p : Rates) : ℝ := p.insertion / p.deletion
def alpha (p : Rates) : ℝ := Real.exp (-p.deletion * p.duration)
def beta (p : Rates) : ℝ :=
  p.insertion * (1 - Real.exp (-(p.deletion - p.insertion) * p.duration)) /
    (p.deletion - p.insertion *
      Real.exp (-(p.deletion - p.insertion) * p.duration))

def kappa (p : Rates) : ℝ :=
  if p.duration = 0 then 1
  else p.deletion * beta p / (p.insertion * (1 - alpha p))

def ordinaryRow (p : Rates) : State → ℝ
  | .paired => (1 - beta p) * rho p * alpha p
  | .insert => beta p
  | .delete => (1 - beta p) * rho p * (1 - alpha p)

def deletedRow (p : Rates) : State → ℝ
  | .paired => kappa p * rho p * alpha p
  | .insert => 1 - kappa p
  | .delete => kappa p * rho p * (1 - alpha p)

/-- Published stationary joint TKF91 kernel, on fragment links. -/
def fragmentKernel (p : Rates) : Kernel where
  start := ordinaryRow p
  step := fun s => match s with
    | .delete => deletedRow p
    | _ => ordinaryRow p
  finish := fun s => match s with
    | .delete => kappa p * (1 - rho p)
    | _ => (1 - beta p) * (1 - rho p)
  empty := (1 - beta p) * (1 - rho p)

def tkf2Kernel (p : Rates) : Kernel := geometricLift p.continuation (fragmentKernel p)

end TkfReversal
