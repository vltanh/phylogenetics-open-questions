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

namespace QuartetFitChallenge
open QuartetFit Filter Topology

theorem basic_contrast (g : Gauge) (x : Data) :
    width g * |A x - B x| ≤ 4 * g.score x := by sorry

theorem width_pos (g : Gauge) : 0 < width g := by sorry

theorem cross_contrasts (g : Gauge) (x : Data) :
    width g * |C x-B x| ≤ 4*g.score x ∧ width g * |C x-A x| ≤ 4*g.score x := by sorry

theorem fit_realizes (x : Data) (hm : MetricInput x) (hab : A x ≤ B x) (hbc : B x ≤ C x) :
    InCone (fit x) := by sorry

theorem fit_score (g : Gauge) (x : Data) (h : B x ≤ C x) :
    g.score (x-fit x) = width g * delta x := by sorry

theorem proj_bound (g : Gauge) (x y : Data) (hab : A x ≤ B x) (hbc : B x ≤ C x)
    (ht : TreeSums y) : width g * delta x ≤ g.score (x-y) := by sorry

theorem strict_split (g : Gauge) (x y : Data) (hab : A x < B x) (hbc : B x ≤ C x)
    (ht : TreeSums y) (hfit : g.score (x-y) ≤ g.score (x-fit x)) : A y < B y ∧ B y = C y := by sorry

theorem recovers (g : Gauge) (x r : Data) (w : ℝ)
    (hB : B r - A r = 2*w) (hC : C r - A r = 2*w)
    (small : g.score (x-r) < width g*w/2) : A x < B x ∧ A x < C x := by sorry

theorem radius_witness (g : Gauge) (w : ℝ) (hw : 0 < w) :
    let r := paths (2*w) (2*w) (2*w) (2*w) w
    let x := boundary w
    MetricInput x ∧ A x = B x ∧ B x < C x ∧ g.score (x-r) = width g*w/2 := by sorry

theorem mismatch_region (l s t : ℝ) (hl : 0 < l) (hs : l < s) (ht : 0 < t) (ht' : t < 1) :
    let x := raw l s t
    A x < C x ∧ (B x < A x ↔ 2*l*s < t*(l^2+s^2)) ∧
    (A x = B x ↔ 2*l*s = t*(l^2+s^2)) := by sorry

theorem empirical_margin (x y : Data) (γ : ℝ) (gapA : γ ≤ A x-B x) (gapC : γ ≤ C x-B x)
    (close : ∀ i, |y i-x i| < γ/4) : B y < A y ∧ B y < C y := by sorry

theorem convergent_pairings (a b c : ℕ → ℝ) (x y z : ℝ)
    (ha : Filter.Tendsto a Filter.atTop (nhds x))
    (hb : Filter.Tendsto b Filter.atTop (nhds y))
    (hc : Filter.Tendsto c Filter.atTop (nhds z))
    (hxy : y < x) (hyz : y < z) :
    ∀ᶠ n in Filter.atTop, b n < a n ∧ b n < c n := by sorry

theorem corrected_path (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    -Real.log (1-2*mismatch (q*r)) = -Real.log q - Real.log r := by sorry

theorem finite_example :
    let x := raw (1/4) (3/4) (3/4)
    A x = 104/128 ∧ B x = 98/128 ∧ C x = 110/128 := by sorry

end QuartetFitChallenge
