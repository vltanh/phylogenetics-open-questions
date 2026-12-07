module
public import Mathlib

@[expose] public section

namespace StarPivot

open scoped BigOperators

structure BranchParams where
  newbornLoop : ℝ
  extinct : ℝ
  survives : ℝ

noncomputable def BranchParams.newbornOnly (p : BranchParams) : ℝ :=
  1 - p.survives - p.extinct

inductive Family where
  | extinct
  | survived (newborns : ℕ)
  | born (extra : ℕ)
  deriving DecidableEq

def Family.newborns : Family → ℕ
  | .extinct => 0
  | .survived count => count
  | .born extra => extra + 1

def Family.survival : Family → Bool
  | .survived _ => true
  | _ => false

structure Trace where
  immortal : ℕ
  mortal : List Family
  deriving DecidableEq

noncomputable def geometricRun {A : Type} (p : BranchParams) (bg : A → ℝ) (count : ℕ)
    (y : List A) : ℝ :=
  (1 - p.newbornLoop) * p.newbornLoop ^ count * ((y.take count).map bg).prod

noncomputable def mortalWeight {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ) :
    List A → List Family → List A → ℝ
  | [], [], [] => 1
  | _ :: x, .extinct :: rest, y =>
    p.extinct * mortalWeight p bg sub x rest y
  | a :: x, .survived count :: rest, b :: y =>
    if count ≤ y.length then
      p.survives * sub a b * geometricRun p bg count y *
        mortalWeight p bg sub x rest (y.drop count)
    else 0
  | _ :: x, .born extra :: rest, b :: y =>
    if extra ≤ y.length then
      p.newbornOnly * bg b * geometricRun p bg extra y *
        mortalWeight p bg sub x rest (y.drop extra)
    else 0
  | _, _, _ => 0

noncomputable def traceWeight {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ)
    (x y : List A) (h : Trace) : ℝ :=
  if h.immortal ≤ y.length then
    geometricRun p bg h.immortal y * mortalWeight p bg sub x h.mortal (y.drop h.immortal)
  else 0

def boundedFamilies (maxRun : ℕ) : ℕ → List (List Family)
  | 0 => [[]]
  | length + 1 =>
    let choices := .extinct :: ((List.range (maxRun + 1)).map Family.survived ++
      (List.range (maxRun + 1)).map Family.born)
    choices.flatMap fun h => (boundedFamilies maxRun length).map (h :: ·)

def boundedTraces (l n : ℕ) : List Trace :=
  (List.range (n + 1)).flatMap fun m =>
    (boundedFamilies n l).map fun h => ⟨m, h⟩

-- A fuel-unfolded version of the defining recursion, with true for G and false for F.
-- Memoized evaluation by (j,q,phase) is the algorithm described in the paper.
noncomputable def suffix {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ) :
    ℕ → Bool → List A → List A → ℝ
  | 0, _, _, _ => 0
  | fuel + 1, true, x, [] => (1 - p.newbornLoop) * suffix p bg sub fuel false x []
  | fuel + 1, true, x, b :: y =>
    (1 - p.newbornLoop) * suffix p bg sub fuel false x (b :: y) +
      p.newbornLoop * bg b * suffix p bg sub fuel true x y
  | _ + 1, false, [], [] => 1
  | _ + 1, false, [], _ :: _ => 0
  | fuel + 1, false, _ :: x, [] => p.extinct * suffix p bg sub fuel false x []
  | fuel + 1, false, a :: x, b :: y =>
    p.extinct * suffix p bg sub fuel false x (b :: y) +
      p.survives * sub a b * suffix p bg sub fuel true x y +
      p.newbornOnly * bg b * suffix p bg sub fuel true x y

noncomputable def branchLikelihood {A : Type} (p : BranchParams) (bg : A → ℝ) (sub : A → A → ℝ)
    (x y : List A) : ℝ :=
  suffix p bg sub (2 * x.length + y.length + 2) true x y

def familyMasks {k : ℕ} (family : Fin k → Family) : List (Bool × Finset (Fin k)) :=
  let survivor := Finset.univ.filter fun i => (family i).survival = true
  let bound := ∑ i, (family i).newborns
  let newborns := (List.range bound).filterMap fun j =>
    let mask := Finset.univ.filter fun i => j < (family i).newborns
    if mask.Nonempty then some (false, mask) else none
  (if survivor.Nonempty then [(true, survivor)] else []) ++ newborns

def markedMasks {k : ℕ} (l : ℕ) (h : Fin k → Trace) : List (Bool × Finset (Fin k)) :=
  familyMasks (fun i =>
    if (h i).immortal = 0 then .extinct else .born ((h i).immortal - 1)) ++
  (List.range l).flatMap fun j =>
    familyMasks (fun i => ((h i).mortal[j]?).getD .extinct)

def law {X : Type} (q : X → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ Summable q ∧ (∑' x, q x) = 1

noncomputable def pivotWeight {X : Type} {k : ℕ} (ell : Fin k → X → ℝ)
    (pivot : Fin k) (x : X) : ℝ :=
  ∏ i ∈ Finset.univ.erase pivot, ell i x

noncomputable def evidence {X : Type} (q w : X → ℝ) : ℝ :=
  ∑' x, q x * w x

noncomputable def posterior {X : Type} (q w : X → ℝ) (x : X) : ℝ :=
  q x * w x / evidence q w

noncomputable def traceConditional {X H : Type} {k : ℕ}
    (ell : Fin k → X → ℝ) (trace : Fin k → X → H → ℝ)
    (x : X) (h : Fin k → H) : ℝ :=
  ∏ i, trace i x (h i) / ell i x

noncomputable def accepted {X : Type} (q w : X → ℝ) (x z : X) : ℝ :=
  q z * min 1 (w z / w x)

noncomputable def kernel {X : Type} [DecidableEq X] (q w : X → ℝ) (x z : X) : ℝ :=
  accepted q w x z + if x = z then 1 - ∑' r, accepted q w x r else 0

noncomputable def evolve {X : Type} (K : X → X → ℝ) : ℕ → (X → ℝ) → X → ℝ
  | 0, initial => initial
  | steps + 1, initial => fun z => ∑' x, evolve K steps initial x * K x z

noncomputable def tv {X : Type} (a b : X → ℝ) : ℝ :=
  (∑' x, |a x - b x|) / 2

end StarPivot
