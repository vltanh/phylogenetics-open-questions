module

public import Mathlib

@[expose] public section

namespace DiscoErrors

open MeasureTheory

inductive Tree (A : Type*) where
  | leaf (x : A)
  | node (l r : Tree A)

def leaves {A : Type*} : Tree A → List A
  | .leaf x => [x]
  | .node l r => leaves l ++ leaves r

def speciesSet {A B : Type*} [DecidableEq A] (species : B → A) (G : Tree B) : Finset A :=
  (leaves G |>.map species).toFinset

inductive NoLoss {A B : Type*} (species : B → A) : Tree A → Tree B → Prop
  | copy (g : B) : NoLoss species (.leaf (species g)) (.leaf g)
  | speciation {T U : Tree A} {G H : Tree B} :
      NoLoss species T G → NoLoss species U H → NoLoss species (.node T U) (.node G H)
  | duplication {T : Tree A} {G H : Tree B} :
      NoLoss species T G → NoLoss species T H → NoLoss species T (.node G H)

inductive Reorder {A : Type*} : Tree A → Tree A → Prop
  | leaf (x : A) : Reorder (.leaf x) (.leaf x)
  | join {x y u v : Tree A} :
      Reorder x u → Reorder y v → Reorder (.node x y) (.node u v)
  | swap {x y u v : Tree A} :
      Reorder x u → Reorder y v → Reorder (.node x y) (.node v u)

inductive RootStep {A : Type*} : Tree A → Tree A → Prop
  | order {x y : Tree A} : Reorder x y → RootStep x y
  | leftToRight (x y z : Tree A) :
      RootStep (.node (.node x y) z) (.node x (.node y z))
  | rightToLeft (x y z : Tree A) :
      RootStep (.node x (.node y z)) (.node (.node x y) z)

noncomputable def process {A B : Type*} [DecidableEq A] (species : B → A) :
    Tree B → Tree B × List (Tree B)
  | .leaf x => (.leaf x, [])
  | .node l r => by
      classical
      let (a, doneL) := process species l
      let (b, doneR) := process species r
      exact if Disjoint (speciesSet species l) (speciesSet species r) then
        (.node a b, doneL ++ doneR)
      else if (speciesSet species a).card ≤ (speciesSet species b).card then
        (b, a :: (doneL ++ doneR))
      else
        (a, b :: (doneL ++ doneR))

noncomputable def outputs {A B : Type*} [DecidableEq A] (species : B → A)
    (gene : Tree B) : List (Tree B) :=
  let (keep, done) := process species gene
  keep :: done

def clades {A : Type*} [DecidableEq A] : Tree A → List (Finset A)
  | .leaf x => [{x}]
  | .node l r => speciesSet id (.node l r) :: (clades l ++ clades r)

def mapTree {A B : Type*} (f : A → B) : Tree A → Tree B
  | .leaf x => .leaf (f x)
  | .node l r => .node (mapTree f l) (mapTree f r)

def displays {A : Type*} [DecidableEq A] (T : Tree A) (a b c d : A) : Prop :=
  ∃ C ∈ clades T, (a ∈ C ∧ b ∈ C ∧ c ∉ C ∧ d ∉ C) ∨
                    (a ∉ C ∧ b ∉ C ∧ c ∈ C ∧ d ∈ C)

noncomputable def integralOn {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) (f : Ω → ℝ) : ℝ :=
  ∫ z in E, f z ∂μ

end DiscoErrors
