module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace QuartetFit

/-- Unordered pairs in the order ab, cd, ac, bd, ad, bc. -/
abbrev Data := Fin 6 → ℝ

def A (x : Data) := x 0 + x 1
def B (x : Data) := x 2 + x 3
def C (x : Data) := x 4 + x 5

/-- A norm invariant under signed coordinate permutations. -/
structure Gauge where
  score : Data → ℝ
  pos : ∀ x, x ≠ 0 → 0 < score x
  scale : ∀ (c : ℝ) x, score (c • x) = |c| * score x
  triangle : ∀ x y, score (x+y) ≤ score x + score y
  symm : ∀ (x y : Data) (σ : Fin 6 ≃ Fin 6), (∀ i, |y i| = |x (σ i)|) → score y = score x

def direction : Data := ![1,1,-1,-1,0,0]
def width (g : Gauge) := g.score direction

def MetricInput (x : Data) : Prop :=
  ∀ a b c : ℝ, (a,b,c) ∈
    [(x 0,x 2,x 5),(x 0,x 4,x 3),(x 1,x 2,x 4),(x 1,x 5,x 3)] →
    a+b ≥ c ∧ b+c ≥ a ∧ c+a ≥ b

/-- The cone of path metrics on ab|cd, including the collapsed internal edge. -/
def paths (a b c d e : ℝ) : Data := ![a+b,c+d,a+c+e,b+d+e,a+d+e,b+c+e]
def InCone (x : Data) : Prop :=
  ∃ a b c d e : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ x = paths a b c d e

def TreeSums (x : Data) : Prop :=
  (A x ≤ B x ∧ B x = C x) ∨ (B x ≤ A x ∧ A x = C x) ∨ (C x ≤ A x ∧ A x = B x)

def delta (x : Data) := (C x - B x)/4
def fit (x : Data) : Data := ![x 0,x 1,x 2+delta x,x 3+delta x,x 4-delta x,x 5-delta x]

def mismatch (q : ℝ) := (1-q)/2
def raw (l s t : ℝ) : Data :=
  ![mismatch (l*s),mismatch (l*s),mismatch (t*l^2),mismatch (t*s^2),
    mismatch (t*l*s),mismatch (t*l*s)]
def boundary (w : ℝ) : Data := ![9*w/2,9*w/2,9*w/2,9*w/2,5*w,5*w]
end QuartetFit
-- END SHARED DEFINITIONS
