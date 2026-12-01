module
public import Mathlib
public section
open scoped Classical

namespace QuartetSensitivity
abbrev Clade := Finset ℕ
abbrev Fork := Clade × Clade

inductive Tree where
  | leaf (label : ℕ)
  | node (left right : Tree)
deriving DecidableEq

def leaves : Tree → Clade
  | .leaf i => {i}
  | .node a b => leaves a ∪ leaves b

def canonical : Tree → Prop
  | .leaf _ => True
  | .node a b => canonical a ∧ canonical b ∧ Disjoint (leaves a) (leaves b) ∧
    ∃ x ∈ leaves a, ∀ y ∈ leaves a ∪ leaves b, x ≤ y

def forks : Tree → List Fork
  | .leaf _ => []
  | .node a b => (leaves a, leaves b) :: (forks a ++ forks b)

def clades : Tree → List Clade
  | .leaf i => [{i}]
  | .node a b => (leaves a ∪ leaves b) :: (clades a ++ clades b)

structure Quartet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

def valid (q : Quartet) (X : Clade) : Prop :=
  [q.a,q.b,q.c,q.d].Nodup ∧ ∀ x ∈ [q.a,q.b,q.c,q.d], x ∈ X

def separates (S : Clade) (a b c d : ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S

def displays (t : Tree) (q : Quartet) : Prop :=
  ∃ S ∈ clades t, separates S q.a q.b q.c q.d ∨ separates S q.c q.d q.a q.b

def side (e : Fork) (x : ℕ) : ℕ := if x ∈ e.1 then 0 else if x ∈ e.2 then 1 else 2

def marks (e : Fork) (q : Quartet) : Prop :=
  let i := side e q.a
  let j := side e q.b
  let k := side e q.c
  let l := side e q.d
  (i = j ∧ [i,k,l].Nodup) ∨ (k = l ∧ [k,i,j].Nodup)

abbrev Votes := List (Quartet × ℤ)
noncomputable def score (w : Votes) (t : Tree) : ℤ :=
  (w.map fun v => if displays t v.1 then v.2 else 0).sum

noncomputable def toll (w : Votes) (e : Fork) : ℤ :=
  (w.map fun v => if marks e v.1 then v.2 else 0).sum

noncomputable def splits (S : Clade) : List Fork :=
  (S.powerset.toList.filter fun A =>
    decide (A ≠ S ∧ ∃ x ∈ A, ∀ y ∈ S, x ≤ y)).map fun A => (A, S \ A)

noncomputable def universeForks (R : Clade) : List Fork :=
  R.powerset.toList.flatMap splits

noncomputable def trees : ℕ → Clade → List Tree
  | 0, _ => []
  | k+1, S =>
    if S.card = 1 then S.toList.map Tree.leaf else
      (splits S).flatMap fun e => (trees k e.1).flatMap fun a =>
        (trees k e.2).map fun b => Tree.node a b

abbrev Best := Option (ℤ × ℕ)

def plus : Best → Best → Best
  | none, y => y
  | x, none => x
  | some (s,k), some (t,l) =>
    if s < t then some (t,l) else if t < s then some (s,k) else some (s,k+l)

def times : Best → Best → Best
  | some (s,k), some (t,l) => some (s+t,k*l)
  | _, _ => none

def combine (xs : List Best) : Best := xs.foldl plus none
def observe (s : ℤ) : Best := some (s,1)
def optimum (ts : List Tree) (f : Tree → ℤ) : Best :=
  combine (ts.map fun t => observe (f t))

noncomputable def inside (w : Votes) : ℕ → Clade → Best
  | 0, _ => none
  | k+1, S =>
    if S.card = 1 then observe 0 else
      combine ((splits S).map fun e =>
        times (times (inside w k e.1) (inside w k e.2)) (observe (toll w e)))

noncomputable def retained (w : Votes) : ℕ → Clade → List Tree
  | 0, _ => []
  | k+1, S =>
    if S.card = 1 then S.toList.map Tree.leaf else
      let value := (inside w (k+1) S).map Prod.fst
      (splits S).flatMap fun e =>
        let branch := times (times (inside w k e.1) (inside w k e.2)) (observe (toll w e))
        if branch.map Prod.fst = value then
          (retained w k e.1).flatMap fun a => (retained w k e.2).map fun b => Tree.node a b
        else []

noncomputable def outside (w : Votes) (R : Clade) : ℕ → Clade → Best
  | 0, S => if S = R then observe 0 else none
  | k+1, S =>
    if S = R then observe 0 else
      combine ((universeForks R).map fun e =>
        if S = e.1 ∨ S = e.2 then
          let sib := if S = e.1 then e.2 else e.1
          times (times (outside w R k (e.1 ∪ e.2)) (inside w R.card sib)) (observe (toll w e))
        else none)

noncomputable def forced (w : Votes) (R : Clade) (e : Fork) : Best :=
  times (times (outside w R R.card (e.1 ∪ e.2)) (inside w R.card e.1))
        (times (inside w R.card e.2) (observe (toll w e)))

noncomputable def conditional (w : Votes) (R : Clade) (q : Quartet) : Best :=
  combine (((universeForks R).filter fun e => decide (marks e q)).map (forced w R))

def resolutions (q : Quartet) : List Quartet :=
  [q, ⟨q.a,q.c,q.b,q.d⟩, ⟨q.a,q.d,q.b,q.c⟩]

noncomputable def restricted (w : Votes) (R : Clade) (q : Quartet) : Best :=
  optimum ((trees R.card R).filter fun t => decide (displays t q)) (score w)

end QuartetSensitivity

namespace QuartetSensitivityChallenge
open QuartetSensitivity

theorem generation (S : Clade) :
    (trees S.card S).Nodup ∧ ∀ t, t ∈ trees S.card S ↔ canonical t ∧ leaves t = S := by
  sorry

theorem marking_forks (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (t : Tree) (ht : t ∈ trees R.card R) :
    ((forks t).filter fun e => decide (marks e q)).length = (if displays t q then 2 else 0) := by
  sorry

theorem enumerate_optima (R : Clade) (r : ℕ) (hr : r ∉ R) (hn : 3 ≤ R.card)
    (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) :
    (retained w R.card R).Nodup ∧ ∀ t, t ∈ retained w R.card R ↔
      t ∈ trees R.card R ∧ ∀ u ∈ trees R.card R, score w u ≤ score w t := by
  sorry

theorem forced_optimum (R : Clade) (r : ℕ) (hr : r ∉ R) (hn : 3 ≤ R.card)
    (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) (e : Fork) (he : e ∈ universeForks R) :
    forced w R e =
      optimum ((trees R.card R).filter fun t => decide (e ∈ forks t)) (fun t => 2 * score w t) := by
  sorry

theorem conditional_optimum (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) :
    conditional w R q = (restricted w R q).map (fun p => (2*p.1, 2*p.2)) := by
  sorry

theorem update_four (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R))
    (δ : Quartet → ℤ) :
    optimum (trees R.card R) (score (w ++ (resolutions q).map (fun p => (p, δ p)))) =
      combine ((resolutions q).map fun p => times (restricted w R p) (observe (δ p))) := by
  sorry

end QuartetSensitivityChallenge
