module

public import Mathlib

@[expose] public section

namespace CriticalFID

inductive State where
  | matchColumn
  | deletion
  | insertion
  deriving DecidableEq

open State

noncomputable def transition (x γ : ℝ) (a b : State) : ℝ :=
  let s := Real.exp (-x)
  let d := γ * (1+x)
  match a, b with
  | matchColumn, matchColumn => 1 - (1+x-s)/d
  | matchColumn, deletion => x/d
  | matchColumn, insertion => (1-s)/d
  | deletion, matchColumn => s/d
  | deletion, deletion => 1-1/d
  | deletion, insertion => (1-s)/d
  | insertion, matchColumn => x*s/((1-s)*d)
  | insertion, deletion => (1-s*(1+x))/((1-s)*d)
  | insertion, insertion => 1-1/d

def flipState : State → State
  | matchColumn => matchColumn
  | deletion => insertion
  | insertion => deletion

def emissions : State → ℕ × ℕ
  | matchColumn => (1, 1)
  | deletion => (1, 0)
  | insertion => (0, 1)

def consumed (path : List State) : ℕ × ℕ :=
  path.foldl (fun old s => (old.1 + (emissions s).1, old.2 + (emissions s).2)) (0, 0)

def wordsOver (alphabet : List State) : ℕ → List (List State)
  | 0 => [[]]
  | k + 1 => alphabet.flatMap fun a => (wordsOver alphabet k).map fun xs => a :: xs

noncomputable def pathWeight (x γ : ℝ) (p : List State) : ℝ :=
  let path := matchColumn :: (p ++ [matchColumn])
  ((path.zip (path.drop 1)).map fun (a,b) => transition x γ a b).prod

noncomputable def gapWeight (x γ : ℝ) (a b : ℕ) : ℝ :=
  (((wordsOver [deletion, insertion] (a+b)).filter fun w =>
      decide (consumed w = (a,b))).map (pathWeight x γ)).sum

abbrev Matching := List (ℕ × ℕ)

def transpose (h : Matching) : Matching :=
  h.map fun (i,j) => (j,i)

def gapSizes (h : Matching) (n m : ℕ) : List (ℕ × ℕ) :=
  let a := (0,0) :: (h ++ [(n+1,m+1)])
  (a.zip (a.drop 1)).map fun (u,v) => (v.1-u.1-1, v.2-u.2-1)

noncomputable def homologyWeight (x γ : ℝ) (h : Matching) (n m : ℕ) : ℝ :=
  ((gapSizes h n m).map fun (a,b) => gapWeight x γ a b).prod

noncomputable def normalizer (x γ : ℝ) (n m : ℕ) : ℝ :=
  let paths := (List.range (n+m+1)).flatMap (wordsOver [matchColumn, deletion, insertion])
  ((paths.filter fun w => decide (consumed w = (n,m))).map (pathWeight x γ)).sum

noncomputable def bridge (x γ : ℝ) (h : Matching) (n m : ℕ) : ℝ :=
  homologyWeight x γ h n m / normalizer x γ n m

noncomputable def letterFactor {A : Type} (eq : A → ℝ) (p : A → A → ℝ)
    (a b : A) : ℝ := p a b / eq b

structure Attachments where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  timeA : ℝ
  timeB : ℝ

def swapArms (s : Attachments) : Attachments :=
  ⟨s.u, s.v, s.b, s.a, s.timeB, s.timeA⟩

noncomputable def fullRatio (p p' s s' f r unchanged oldEdges newEdges : ℝ) : ℝ :=
  (p' * s' * unchanged * newEdges * r * oldEdges) /
    (p * s * unchanged * oldEdges * f * newEdges)

end CriticalFID
