import Mathlib

noncomputable section

namespace BatchPOA

variable {d n m r : ℕ}

structure Graph (d n : ℕ) where
  scores : Fin n → Fin d → ℤ
  pred : Fin n → Finset (Fin n)

def Topological (g : Graph d n) : Prop :=
  ∀ u v, u ∈ g.pred v → u.val < v.val

structure Signature (d : ℕ) where
  profile : Fin d → ℤ
  predClasses : Finset ℕ
  deriving DecidableEq

def intern (key : Signature d) : List (Signature d) → ℕ × List (Signature d)
  | [] => (0, [key])
  | head :: tail =>
      if key = head then (0, head :: tail) else
        let next := intern key tail
        (next.1 + 1, head :: next.2)

def build (g : Graph d n) : List (Signature d) × (Fin n → ℕ) :=
  (List.finRange n).foldl (fun state v =>
    let key : Signature d := ⟨g.scores v, (g.pred v).image state.2⟩
    let updated := intern key state.1
    (updated.2, Function.update state.2 v updated.1)) ([], fun _ => 0)

def quotient (keys : List (Signature d)) : Graph d keys.length where
  scores := fun u => (keys.get u).profile
  pred := fun u => Finset.univ.filter (fun v : Fin keys.length =>
    v.val ∈ (keys.get u).predClasses)

structure Projection (g : Graph d n) (q : Graph d m) where
  vertex : Fin n → Fin m
  scores_eq : ∀ v, q.scores (vertex v) = g.scores v
  pred_eq : ∀ v, (g.pred v).image vertex = q.pred (vertex v)

def DistinctSignatures (q : Graph d m) : Prop :=
  ∀ u v, q.scores u = q.scores v → q.pred u = q.pred v → u = v

def IsPath (g : Graph d n) (path : List (Fin n)) : Prop :=
  ∀ uv ∈ path.zip (path.drop 1), uv.1 ∈ g.pred uv.2

def EndsAt (g : Graph d n) (path : List (Fin n)) (v : Fin n) : Prop :=
  IsPath g path ∧ path.getLast? = some v

def reverse (g : Graph d n) : Graph d n where
  scores := g.scores
  pred := fun v => Finset.univ.filter (fun u => v ∈ g.pred u)

structure Gaps where
  openI : ℕ
  extendI : ℕ
  openD : ℕ
  extendD : ℕ

inductive Step (d n : ℕ) where
  | pair (a : Fin d) (v : Fin n)
  | queryOnly (a : Fin d)
  | graphOnly (v : Fin n)

inductive Mode where
  | paired
  | queryOnly
  | graphOnly
  deriving DecidableEq

def Step.letter : Step d n → Option (Fin d)
  | .pair a _ | .queryOnly a => some a
  | .graphOnly _ => none

def Step.node : Step d n → Option (Fin n)
  | .pair _ v | .graphOnly v => some v
  | .queryOnly _ => none

def Step.mode : Step d n → Mode
  | .pair _ _ => .paired
  | .queryOnly _ => .queryOnly
  | .graphOnly _ => .graphOnly

def increment (g : Graph d n) (costs : Gaps) (last : Mode) : Step d n → ℤ
  | .pair a v => g.scores v a
  | .queryOnly _ => -((if last = .queryOnly then costs.extendI else costs.openI : ℕ) : ℤ)
  | .graphOnly _ => -((if last = .graphOnly then costs.extendD else costs.openD : ℕ) : ℤ)

def alignmentScore (g : Graph d n) (costs : Gaps) (steps : List (Step d n)) : ℤ :=
  (steps.foldl (fun acc step =>
    (step.mode, acc.2 + increment g costs acc.1 step)) (.paired, 0)).2

def endpointScores (g : Graph d n) (costs : Gaps) (x : List (Fin d))
    (v : Fin n) (mode : Mode) : Set ℤ :=
  {z | z = 0 ∨ ∃ steps : List (Step d n),
    EndsAt g (steps.filterMap Step.node) v ∧
    (∃ pre, x = pre ++ steps.filterMap Step.letter) ∧
    steps.getLast?.map Step.mode = some mode ∧ alignmentScore g costs steps = z}

def scoresFor (g : Graph d n) (costs : Gaps) (x : List (Fin d)) : Set ℤ :=
  {z | z = 0 ∨ ∃ steps : List (Step d n),
    IsPath g (steps.filterMap Step.node) ∧
    (∃ a b, x = a ++ steps.filterMap Step.letter ++ b) ∧ alignmentScore g costs steps = z}

def maxOn (ids : Finset (Fin m)) (score : Fin m → ℤ) : ℤ :=
  (ids.toList.map score).foldl max 0

def posting (members : Fin r → Finset (Fin m)) (u : Fin m) : Finset (Fin r) :=
  Finset.univ.filter (fun f => u ∈ members f)

def pooledMax (members : Fin r → Finset (Fin m)) (score : Fin m → ℤ)
    (families : Finset (Fin r)) : ℤ :=
  maxOn (Finset.univ.filter (fun u => posting members u = families)) score

def reported (members : Fin r → Finset (Fin m)) (score : Fin m → ℤ) (f : Fin r) : ℤ :=
  let groups := (Finset.univ.image (posting members)).toList
  let relevant := groups.filter (fun group => decide (f ∈ group))
  (relevant.map (pooledMax members score)).foldl max 0

def binaryGraph (pred : Fin n → Finset (Fin n)) (label : Fin n → Fin 2) : Graph 2 n :=
  ⟨fun v a => if a = label v then 1 else -1, pred⟩

def unitCosts : Gaps := ⟨1, 1, 1, 1⟩

def spells (g : Graph 2 n) (label : Fin n → Fin 2) (word : List (Fin 2)) : Prop :=
  ∃ path : List (Fin n), IsPath g path ∧ path.map label = word

end BatchPOA
