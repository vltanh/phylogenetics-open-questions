module
public import Mathlib

@[expose] public noncomputable section
namespace RelativeBlocks

/-- Mean word length, survival probability and conditional spin correlation. -/
structure Branch where
  m : ℝ
  p : ℝ
  θ : ℝ
  hp : 0 < p
  hp1 : p ≤ 1
  hm : p ≤ m
  ht : 0 < θ
  ht1 : θ ≤ 1
  strict : (p * θ)^2 < m

def transmission (e : Branch) : ℝ := e.p * e.θ

def attenuation (e : Branch) : ℝ := transmission e / Real.sqrt e.m

def signal (es : List Branch) : ℝ := (es.map transmission).prod

def growth (es : List Branch) : ℝ := (es.map Branch.m).prod

def pathLength (es : List Branch) : ℝ := (es.map fun e => -Real.log (attenuation e)).sum

abbrev Word := List Bool

def spinTotal (s : Word) : ℝ := (s.map (fun a => if a then (1:ℝ) else -1)).sum

/-- Expectations of descendant word statistics given the starting word. -/
abbrev Operator := (Word → ℝ) → Word → ℝ

def ancestral (E : Branch → Operator) (es : List Branch) (f : Word → ℝ) : Word → ℝ :=
  es.foldr E f

def expectedSize (s : Word) : ℝ := s.length

def edgeLaw (E : Branch → Operator) : Prop :=
  (∀ e c s, E e (fun x => c * spinTotal x) s = c * transmission e * spinTotal s) ∧
  (∀ e c s, E e (fun x => c * expectedSize x) s = c * e.m * expectedSize s)

end RelativeBlocks
