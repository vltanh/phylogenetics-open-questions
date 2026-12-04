module
public import Mathlib
@[expose] public section
noncomputable section
namespace ClockLikelihood
open scoped BigOperators

inductive Shape where
  | tip (label : ℕ)
  | fork (left right : Shape)
  deriving DecidableEq

inductive EdgeTree where
  | tip (label : ℕ)
  | fork (a b : ℝ) (left right : EdgeTree)

inductive HeightTree where
  | tip (label : ℕ)
  | fork (time : ℝ) (left right : HeightTree)

def EdgeTree.shape : EdgeTree → Shape
  | .tip i => .tip i
  | .fork _ _ l r => .fork l.shape r.shape

def HeightTree.age : HeightTree → ℝ
  | .tip _ => 0
  | .fork h _ _ => h

def HeightTree.feasible : HeightTree → Prop
  | .tip _ => True
  | .fork h l r => l.age ≤ h ∧ r.age ≤ h ∧ l.feasible ∧ r.feasible

def HeightTree.edges : HeightTree → EdgeTree
  | .tip i => .tip i
  | .fork h l r => .fork (h - l.age) (h - r.age) l.edges r.edges

/-- Nonnegative branches with every descending root-to-tip path of length D. -/
def EdgeTree.commonDepth : EdgeTree → ℝ → Prop
  | .tip _, d => d = 0
  | .fork a b l r, d => 0 ≤ a ∧ 0 ≤ b ∧ l.commonDepth (d-a) ∧ r.commonDepth (d-b)

abbrev Base := Fin 4
structure Model where
  pi : Base → ℝ
  positive : ∀ i, 0 < pi i
  normalized : ∑ i, pi i = 1
  rate : ℝ
  rate_pos : 0 < rate

def kernel (m : Model) (t : ℝ) (i j : Base) : ℝ :=
  Real.exp (-m.rate*t) * (if i = j then 1 else 0) +
  (1 - Real.exp (-m.rate*t)) * m.pi j

def cond (m : Model) (site : ℕ → Base) : EdgeTree → Base → ℝ
  | .tip i, s => if site i = s then 1 else 0
  | .fork a b l r, s =>
    (∑ j, kernel m a s j * cond m site l j) *
    (∑ j, kernel m b s j * cond m site r j)

def lik (m : Model) (sites : List (ℕ → Base)) (t : EdgeTree) : ℝ :=
  (sites.map (fun p => ∑ j, m.pi j * cond m p t j)).prod

def ageValues (s : Shape) (m : Model) (sites : List (ℕ → Base)) : Set ℝ :=
  {v | ∃ h : HeightTree, h.feasible ∧ h.edges.shape = s ∧ lik m sites h.edges = v}

def clockValues (s : Shape) (m : Model) (sites : List (ℕ → Base)) : Set ℝ :=
  {v | ∃ t : EdgeTree, (∃ d, t.commonDepth d) ∧ t.shape = s ∧ lik m sites t = v}

def statistic (free clock : ℝ) : ℝ := 2 * (free - clock)
end ClockLikelihood

namespace ClockLikelihoodChallenge
open ClockLikelihood

theorem age_representation (t : EdgeTree) (d : ℝ) :
    t.commonDepth d ↔ ∃ h : HeightTree, h.feasible ∧ h.age = d ∧ h.edges = t := by
  sorry

theorem same_likelihood_values (s : Shape) (m : Model) (sites : List (ℕ → Base)) :
    ageValues s m sites = clockValues s m sites := by
  sorry

theorem dimension_difference (n : ℕ) (hn : 2 ≤ n) :
    (2*n-3) - (n-1) = n-2 := by
  sorry

theorem globin_comparison :
    statistic (-10130.14) (-10132.47) = 4.66 := by
  sorry

end ClockLikelihoodChallenge
