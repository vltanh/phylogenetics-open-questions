import Mathlib

noncomputable section
open scoped BigOperators Classical

/- Independent specification: no proof-library imports. -/

-- BEGIN SHARED DEFINITIONS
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

namespace TkfReversal

def consecutiveEdges : State → List State → List (State × State)
  | _, [] => []
  | s, t :: ts => (s, t) :: consecutiveEdges t ts

def finalState : State → List State → State
  | s, [] => s
  | _, t :: ts => finalState t ts

/-- `true` is a fragment boundary. An uncut change of state is impossible. -/
def boundaryWeight (K : Kernel) (r : ℝ) (edge : State × State) (cut : Bool) : ℝ :=
  if cut then (1 - r) * K.step edge.1 edge.2
  else if edge.1 = edge.2 then r else 0

/-- A literal finite sum over all binary boundary masks, including zero-weight invalid masks. -/
def nonemptyFragmentMarginal (K : Kernel) (r : ℝ) (s : State) (w : List State) : ℝ :=
  ∑ cut : Fin (consecutiveEdges s w).length → Bool,
    K.start s *
      (∏ i, boundaryWeight K r ((consecutiveEdges s w).get i) (cut i)) *
        ((1 - r) * K.finish (finalState s w))

def fragmentMarginal (K : Kernel) (r : ℝ) : List State → ℝ
  | [] => K.empty
  | s :: w => nonemptyFragmentMarginal K r s w

end TkfReversal

namespace TkfReversal

/-- A gap block stores its interleaving and the two unmatched words in row order. -/
structure GapData (α : Type*) where
  shape : List Bool
  upper : List α
  lower : List α

def ValidGap {α : Type*} (g : GapData α) : Prop :=
  gapCount false g.shape = g.upper.length ∧ gapCount true g.shape = g.lower.length

def reverseGapData {α : Type*} (g : GapData α) : GapData α where
  shape := reverseGap g.shape
  upper := g.lower
  lower := g.upper

/-- A decorated alignment in its unique gap-block normal form. -/
inductive Alignment (α : Type*) where
  | final (gap : GapData α)
  | matched (gap : GapData α) (upper lower : α) (rest : Alignment α)

def ValidAlignment {α : Type*} : Alignment α → Prop
  | .final g => ValidGap g
  | .matched g _ _ A => ValidGap g ∧ ValidAlignment A

def alignmentProfile {α : Type*} : Alignment α → Profile
  | .final g => .final g.shape
  | .matched g _ _ A => .matched g.shape (alignmentProfile A)

def reverseAlignment {α : Type*} : Alignment α → Alignment α
  | .final g => .final (reverseGapData g)
  | .matched g x y A => .matched (reverseGapData g) y x (reverseAlignment A)

def upperWord {α : Type*} : Alignment α → List α
  | .final g => g.upper
  | .matched g x _ A => g.upper ++ x :: upperWord A

def lowerWord {α : Type*} : Alignment α → List α
  | .final g => g.lower
  | .matched g _ y A => g.lower ++ y :: lowerWord A

def gapEmission {α : Type*} (π : α → ℝ) (g : GapData α) : ℝ :=
  (g.upper.map π).prod * (g.lower.map π).prod

def emissionWeight {α : Type*} (π : α → ℝ) (P : α → α → ℝ) : Alignment α → ℝ
  | .final g => gapEmission π g
  | .matched g x y A => gapEmission π g * (π x * P x y) * emissionWeight π P A

def jointWeight {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (A : Alignment α) : ℝ :=
  profileWeight (tkf2Kernel p) (alignmentProfile A) * emissionWeight π P A

def conditionalWeight {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (prior : List α → ℝ) (A : Alignment α) : ℝ :=
  jointWeight p π P A / prior (upperWord A)

end TkfReversal
-- END SHARED DEFINITIONS

namespace TkfReversalChallenge

open TkfReversal

theorem scalarGap_criterion (d : ℝ) (a z : Bool → ℝ) (T : Bool → Bool → ℝ)
    (hne : a true * z true ≠ 0) :
    (∀ g, scalarGapWeight d a z T (reverseGap g) = scalarGapWeight d a z T g) ↔
      T true true = T false false ∧ a true * z true = a false * z false := by
  sorry

theorem kernel_gap_criterion (K : Kernel)
    (hne : leftEntry K false .insert * rightExit K false .insert ≠ 0) :
    (∀ left right g, gapWeight K left right (reverseGap g) = gapWeight K left right g) ↔
      Balanced K := by
  sorry

theorem profile_weight_factorization (K : Kernel) (left : Bool) (A : Profile) :
    wordWeightFrom K left (profileWord A) = blockWeightFrom K left A := by
  sorry

theorem profileWeight_reversal (K : Kernel) (hK : Balanced K) (A : Profile) :
    profileWeight K (reverseProfile A) = profileWeight K A := by
  sorry

theorem geometricLift_balanced (K : Kernel) (hK : Balanced K) (r : ℝ) :
    Balanced (geometricLift r K) := by
  sorry

theorem finite_boundary_marginal {n : ℕ} (K : Kernel) (r : ℝ)
    (edges : Fin n → State × State) :
    (∑ cut : Fin n → Bool, ∏ i, boundaryWeight K r (edges i) (cut i)) =
      ∏ i, (geometricLift r K).step (edges i).1 (edges i).2 := by
  sorry

theorem fragmentMarginal_eq_wordWeight (K : Kernel) (r : ℝ) (w : List State) :
    fragmentMarginal K r w = wordWeight (geometricLift r K) w := by
  sorry

theorem tkf2_hidden_fragment_formula (p : Rates) (A : Profile) :
    fragmentMarginal (fragmentKernel p) p.continuation (profileWord A) =
      profileWeight (tkf2Kernel p) A := by
  sorry

theorem tkf_balance_identity (p : Rates) :
    beta p = rho p * (1 - alpha p) * kappa p := by
  sorry

theorem fragmentKernel_balanced (p : Rates) : Balanced (fragmentKernel p) := by
  sorry

theorem tkf2Kernel_balanced (p : Rates) : Balanced (tkf2Kernel p) := by
  sorry

theorem tkf2_profile_reversal (p : Rates) (A : Profile) :
    profileWeight (tkf2Kernel p) (reverseProfile A) = profileWeight (tkf2Kernel p) A := by
  sorry

theorem tkf2_marginal_reversal (p : Rates) (A : Profile) :
    fragmentMarginal (fragmentKernel p) p.continuation (profileWord (reverseProfile A)) =
      fragmentMarginal (fragmentKernel p) p.continuation (profileWord A) := by
  sorry

theorem reverseGap_involutive (g : List Bool) : reverseGap (reverseGap g) = g := by
  sorry

theorem reverseProfile_involutive (A : Profile) :
    reverseProfile (reverseProfile A) = A := by
  sorry

theorem rowLength_reverse (side : Bool) (A : Profile) :
    rowLength side (reverseProfile A) = rowLength (!side) A := by
  sorry

theorem homology_reverse (A : Profile) :
    homology (reverseProfile A) = (homology A).map Prod.swap := by
  sorry

theorem reverseAlignment_involutive {α : Type*} (A : Alignment α) :
    reverseAlignment (reverseAlignment A) = A := by
  sorry

theorem reverseAlignment_valid {α : Type*} (A : Alignment α) (hA : ValidAlignment A) :
    ValidAlignment (reverseAlignment A) := by
  sorry

theorem alignment_rows_reverse {α : Type*} (A : Alignment α) :
    upperWord (reverseAlignment A) = lowerWord A ∧
      lowerWord (reverseAlignment A) = upperWord A := by
  sorry

theorem alignment_homology_reverse {α : Type*} (A : Alignment α) :
    homology (alignmentProfile (reverseAlignment A)) =
      (homology (alignmentProfile A)).map Prod.swap := by
  sorry

theorem emissionWeight_reverse {α : Type*} (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (A : Alignment α) :
    emissionWeight π P (reverseAlignment A) = emissionWeight π P A := by
  sorry

theorem tkf2_joint_reversal {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x) (A : Alignment α) :
    jointWeight p π P (reverseAlignment A) = jointWeight p π P A := by
  sorry

theorem tkf2_reversal_complete {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (A : Alignment α) (hA : ValidAlignment A) :
    ValidAlignment (reverseAlignment A) ∧
      reverseAlignment (reverseAlignment A) = A ∧
      upperWord (reverseAlignment A) = lowerWord A ∧
      lowerWord (reverseAlignment A) = upperWord A ∧
      homology (alignmentProfile (reverseAlignment A)) =
        (homology (alignmentProfile A)).map Prod.swap ∧
      jointWeight p π P (reverseAlignment A) = jointWeight p π P A := by
  sorry

theorem conditional_reversal {α : Type*} (p : Rates) (π : α → ℝ) (P : α → α → ℝ)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (prior : List α → ℝ) (A : Alignment α) (hx : prior (upperWord A) ≠ 0) :
    conditionalWeight p π P prior (reverseAlignment A) =
      (prior (upperWord A) / prior (lowerWord A)) * conditionalWeight p π P prior A := by
  sorry

end TkfReversalChallenge
