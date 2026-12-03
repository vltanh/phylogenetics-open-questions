import Mathlib

namespace IndelignMerge

open scoped BigOperators

abbrev Coord (r : ℕ) := Fin r → ℕ
abbrev Step (r : ℕ) := Finset (Fin r)
abbrev Occupancy (t : ℕ) := Finset (Fin t)
abbrev ColumnToken (r : ℕ) := Fin r × ℕ

def emptyCoord {r : ℕ} : Coord r := fun _ => 0

def advance {r : ℕ} (x : Coord r) (d : Step r) : Coord r :=
  fun i => x i + if i ∈ d then 1 else 0

def legalStep {r : ℕ} (lengths x : Coord r) (d : Step r) : Prop :=
  d.Nonempty ∧ ∀ i ∈ d, x i < lengths i

def emitTokens {r : ℕ} (x : Coord r) (d : Step r) : Finset (ColumnToken r) :=
  d.image fun g => (g, x g)

def decode {r : ℕ} (x : Coord r) : List (Step r) → List (Finset (ColumnToken r))
  | [] => []
  | d :: ds => emitTokens x d :: decode (advance x d) ds

def legalMerge {r : ℕ} (lengths : Coord r) (xs : List (Step r)) : Prop :=
  (∀ d ∈ xs, d.Nonempty) ∧ xs.foldl advance emptyCoord = lengths

def respectsPins {r : ℕ} (pins : List (Finset (ColumnToken r)))
    (columns : List (Finset (ColumnToken r))) : Prop :=
  ∀ pin ∈ pins, ∀ col ∈ columns, ¬ Disjoint pin col → pin ⊆ col

def preservesBlock {t : ℕ} (leaves old new : Occupancy t) : Prop :=
  old ∩ leaves = new ∩ leaves → old = new

inductive Law where
  | table (values : List ℚ)
  | geometric (q : ℚ)

def lengthWeight : Law → ℕ → ℚ
  | .table weights, k => weights[k - 1]?.getD 0
  | .geometric q, k => (1 - q) * q^(k - 1)

def openWeight : Law → ℚ
  | .table _ => 1
  | .geometric q => 1 - q

def extendWeight : Law → ℕ → ℕ × ℚ
  | .table w, k => (k + 1, if k + 1 ≤ w.length then 1 else 0)
  | .geometric q, _ => (1, q)

def finishWeight : Law → ℕ → ℚ
  | .table w, k => lengthWeight (.table w) k
  | .geometric _, _ => 1

structure EdgeRates where
  pI : ℚ
  pD : ℚ
  insertions : Law
  deletions : Law

structure Rules where
  commonLengths : Bool
  splitDeletions : Bool

inductive Phase where
  | ready
  | afterInsert
  | afterDelete
  | insertion (count : ℕ) (fresh : Bool)
  | deletion (count : ℕ) (fresh : Bool)
  deriving DecidableEq

inductive ColumnAction where
  | silence
  | ins
  | del
  | matched
  deriving DecidableEq

def noInsertion (e : EdgeRates) (s : Phase) : ℚ :=
  if s = .afterInsert then 1 else 1 - e.pI

def finishEvent (e : EdgeRates) (rules : Rules) : Phase → List (Phase × ℚ)
  | .insertion k true => [(.afterInsert, finishWeight e.insertions k)]
  | .deletion k true =>
      [(if rules.splitDeletions then .ready else .afterDelete, finishWeight e.deletions k)]
  | _ => []

def atWidget (e : EdgeRates) (s : Phase) : ColumnAction → List (Phase × ℚ)
  | .silence => [(s, 1)]
  | .ins => if s = .afterInsert then [] else
      [(.insertion 1 true, e.pI * openWeight e.insertions)]
  | .del => if s = .afterDelete then [] else
      [(.deletion 1 true, noInsertion e s * e.pD * openWeight e.deletions)]
  | .matched => [(.ready, noInsertion e s * (1 - e.pD))]

def edgeNext (e : EdgeRates) (r : Rules) (cut : Bool) (a : ColumnAction) (s : Phase) :
    List (Phase × ℚ) :=
  let close := if cut then
    (finishEvent e r s).flatMap fun z =>
      (atWidget e z.1 a).map fun w => (w.1, z.2 * w.2)
    else []
  match s with
  | .insertion k _ =>
      (match a with
        | .ins => let z := extendWeight e.insertions k; [(.insertion z.1 true, z.2)]
        | .silence => if r.commonLengths then [] else [(.insertion k false, 1)]
        | _ => []) ++ close
  | .deletion k _ =>
      (match a with
        | .del => let z := extendWeight e.deletions k; [(.deletion z.1 true, z.2)]
        | .silence => if r.commonLengths then [] else [(.deletion k false, 1)]
        | _ => []) ++ close
  | _ => atWidget e s a

def edgeTerminal (e : EdgeRates) (r : Rules) (s : Phase) : ℚ :=
  match s with
  | .insertion _ _ | .deletion _ _ =>
      ((finishEvent e r s).map fun z => z.2 * noInsertion e z.1).sum
  | _ => noInsertion e s

structure JointState (r t : ℕ) where
  position : Coord r
  previous : Occupancy t
  phases : List Phase
  rootLength : ℕ

def best (values : List ℚ) : ℚ := values.foldl max 0

def roll (values : List (List (Phase × ℚ))) : List (List Phase × ℚ) :=
  values.foldr
    (fun next accum => next.flatMap fun a => accum.map fun b => (a.1 :: b.1, a.2 * b.2))
    [([], 1)]

def acceptingWeights {State : Type} (arcs : State → List (State × ℚ))
    (finish : State → ℚ) : ℕ → State → List ℚ
  | 0, s => [finish s]
  | n + 1, s => finish s :: (arcs s).flatMap fun step =>
      (acceptingWeights arcs finish n step.1).map fun x => step.2 * x

def dynamicScore {State : Type} (arcs : State → List (State × ℚ))
    (finish : State → ℚ) : ℕ → State → ℚ
  | 0, s => max 0 (finish s)
  | n + 1, s => best (finish s :: (arcs s).map (fun a =>
      a.2 * dynamicScore arcs finish n a.1))

def flankIncumbent (m : ℕ) : ℚ :=
  ((3 : ℚ) / 64)^(2*m) * (((3 : ℚ) / 4)^(2*m+1) * ((3 : ℚ) / 4)^(2*m))^2

def flankAlternative (m : ℕ) : ℚ :=
  ((7 : ℚ) / 64)^m * ((1 : ℚ) / 4)^(2*m) *
    (((3 : ℚ) / 4)^(2*m+1) * ((3 : ℚ) / 4)^(2*m)) *
    (((3 : ℚ) / 4)^(m+1) * ((3 : ℚ) / 4)^m *
      ((1 : ℚ) / 4)^2 * ((1 : ℚ) / 2)^(2*m))

end IndelignMerge
