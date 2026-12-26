import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace FirstShape

inductive Shape where
  | leaf : Shape
  | fork : Shape → Shape → Shape
  deriving DecidableEq, Repr

namespace Shape

def leaves : Shape → ℕ
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def rootedCherries : Shape → ℕ
  | .leaf => 0
  | .fork a b => rootedCherries a + rootedCherries b +
      (if a = .leaf ∧ b = .leaf then 1 else 0)

/-- A distinguished extra leaf is attached above the root. -/
def cherries : Shape → ℕ
  | .leaf => 0
  | .fork a b => rootedCherries (.fork a b) +
      (if a = .leaf then 1 else 0) + (if b = .leaf then 1 else 0)

end Shape

/-- The coefficient of z^j for one specified root set of size i is denoted a_j,
b_j, c_j, d_j for i = 1, 2, 3, 4. Constant a_0 = 1 is implicit; impossible
low-degree coefficients vanish. -/
structure Profile where
  a1 : ℚ
  a2 : ℚ
  a3 : ℚ
  b1 : ℚ
  b2 : ℚ
  b3 : ℚ
  c2 : ℚ
  c3 : ℚ
  d3 : ℚ
  deriving Repr

def zeroProfile : Profile := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The exact intersection/union Fitch recurrence, truncated after degree three. -/
def merge (x : ℚ) (u v : Profile) : Profile where
  a1 := u.a1 + v.a1 + x * (u.b1 + v.b1)
  a2 := u.a2 + v.a2 + u.a1 * v.a1 +
    x * (u.b2 + v.b2 + u.a1 * v.b1 + u.b1 * v.a1) +
    x * (x - 1) * u.b1 * v.b1 + x * (x - 1) / 2 * (u.c2 + v.c2)
  a3 := u.a3 + v.a3 + u.a1 * v.a2 + u.a2 * v.a1 +
    x * (u.b3 + v.b3 + u.a1 * v.b2 + u.b2 * v.a1 +
      u.b1 * v.a2 + u.a2 * v.b1) +
    x * (x - 1) * (u.b1 * v.b2 + u.b2 * v.b1) +
    x * (x - 1) / 2 * (u.c3 + v.c3 + u.a1 * v.c2 + u.c2 * v.a1) +
    x * (x - 1) * (x - 2) / 2 * (u.b1 * v.c2 + u.c2 * v.b1) +
    x * (x - 1) * (x - 2) / 6 * (u.d3 + v.d3)
  b1 := 2
  b2 := 2 * (u.a1 + v.a1) + u.b1 * v.b1
  b3 := 2 * (u.a2 + v.a2 + u.a1 * v.a1) + u.b1 * v.b2 + u.b2 * v.b1 +
    (x - 1) * (u.b1 * v.c2 + u.c2 * v.b1)
  c2 := 3 * (u.b1 + v.b1)
  c3 := 3 * (u.b2 + v.b2 + u.a1 * v.b1 + u.b1 * v.a1)
  d3 := 4 * (u.c2 + v.c2) + 6 * u.b1 * v.b1

def profile (x : ℚ) : Shape → Profile
  | .leaf => zeroProfile
  | .fork a b => merge x (profile x a) (profile x b)

/-- Leaf count, nonleaf indicator, sum/product of the children's nonleaf
indicators, and rooted cherry count. All are rational-valued integer quantities. -/
structure Stats where
  n : ℚ
  i : ℚ
  s : ℚ
  h : ℚ
  c : ℚ
  deriving Repr

def joinStats (u v : Stats) : Stats :=
  ⟨u.n + v.n, 1, u.i + v.i, u.i * v.i,
    u.c + v.c + 1 - u.i - v.i + u.i * v.i⟩

def stats : Shape → Stats
  | .leaf => ⟨1, 0, 0, 0, 0⟩
  | .fork a b => joinStats (stats a) (stats b)

def lowA1 (x : ℚ) (g : Stats) : ℚ := 2 * x * (g.n - 1 - g.i)
def lowB1 (g : Stats) : ℚ := 2 * g.i
def lowB2 (x : ℚ) (g : Stats) : ℚ :=
  4 * x * (g.n - 1 - g.i - g.s) + 4 * g.h
def lowC2 (g : Stats) : ℚ := 6 * g.s
def lowA2 (x : ℚ) (g : Stats) : ℚ :=
  x * ((g.n - 3) * ((2 * g.n - 5) * x - 3) +
    (5 * x + 3) * g.i + (x + 3) * g.s - 4 * g.h - 6 * x - 6)

/-- Degree-three count with a distinguished pendant color fixed. -/
def third (x : ℚ) (p : Profile) : ℚ :=
  p.a3 + x * p.b3 + x * (x - 1) / 2 * p.c3 +
    x * (x - 1) * (x - 2) / 6 * p.d3 + x * p.a2 +
    x * (x - 1) / 2 * p.b2 + x * (x - 1) * (x - 2) / 6 * p.c2

/-- The closed formula divided by r. Here n is the total unrooted leaf count. -/
def closedThird (x n c : ℚ) : ℚ :=
  x ^ 3 * (4 * n ^ 3 - 36 * n ^ 2 + 107 * n - 105) / 3 +
    x ^ 2 * (-2 * c - 6 * n ^ 2 + 37 * n - 51) + x * (2 * c + 8 * n - 34)

/-- Boundary-corrected invariant, valid even for rooted subtrees with 1 or 2 leaves. -/
def correctedThird (x : ℚ) (g : Stats) : ℚ :=
  closedThird x (g.n + 1) (g.c + 2 - g.s) +
    x * (x ^ 2 + 5 * x + 14) * (1 - g.i) + 4 * x * (g.i - g.s + g.h)

def firstCount (r : ℚ) (t : Shape) : ℚ :=
  r * ((profile (r - 1) t).a1 + (r - 1) * (profile (r - 1) t).b1 + (r - 1))

def secondCount (r : ℚ) (t : Shape) : ℚ :=
  let x := r - 1
  let p := profile x t
  r * (p.a2 + x * p.b2 + x * (x - 1) / 2 * p.c2 +
    x * p.a1 + x * (x - 1) / 2 * p.b1)

def thirdCount (r : ℚ) (t : Shape) : ℚ := r * third (r - 1) (profile (r - 1) t)

def closedSecond (r n : ℚ) : ℚ :=
  r * (r - 1) * ((2 * n ^ 2 - 9 * n + 10) * (r - 1) - 3 * n + 8)

/-- The theorem covers unrooted binary trees with at least four leaves. -/
def Large (t : Shape) : Prop := 3 ≤ t.leaves

/-- The precise simultaneous invariant used by the proof. -/
structure Invariant (x : ℚ) (t : Shape) : Prop where
  a1 : (profile x t).a1 = lowA1 x (stats t)
  b1 : (profile x t).b1 = lowB1 (stats t)
  a2 : (profile x t).a2 = lowA2 x (stats t)
  b2 : (profile x t).b2 = lowB2 x (stats t)
  c2 : (profile x t).c2 = lowC2 (stats t)
  third : third x (profile x t) = correctedThird x (stats t)

end FirstShape
-- END SHARED DEFINITIONS

namespace FirstShapeChallenge
open FirstShape

theorem profile_invariant (x : ℚ) (t : Shape) : Invariant x t := by
  sorry

theorem stats_n (t : Shape) : (stats t).n = (t.leaves : ℚ) := by
  sorry

theorem stats_c (t : Shape) : (stats t).c = (t.rootedCherries : ℚ) := by
  sorry

theorem large_stats (t : Shape) (ht : Large t) :
    (stats t).i = 1 ∧ (stats t).i - (stats t).s + (stats t).h = 0 ∧
      (stats t).c + 2 - (stats t).s = (t.cherries : ℚ) := by
  sorry

theorem corrected_count (r : ℚ) (t : Shape) :
    thirdCount r t = r * correctedThird (r - 1) (stats t) := by
  sorry

theorem first_count_formula (r : ℚ) (t : Shape) :
    firstCount r t = r * (r - 1) * (2 * ((t.leaves : ℚ) + 1) - 3) := by
  sorry

theorem second_count_formula (r : ℚ) (t : Shape) (ht : Large t) :
    secondCount r t = closedSecond r ((t.leaves : ℚ) + 1) := by
  sorry

theorem third_count_formula (r : ℚ) (t : Shape) (ht : Large t) :
    thirdCount r t = r * closedThird (r - 1) ((t.leaves : ℚ) + 1)
      (t.cherries : ℚ) := by
  sorry

theorem third_difference (r : ℚ) (a b : Shape) (ha : Large a) (hb : Large b)
    (hn : a.leaves = b.leaves) :
    thirdCount r a - thirdCount r b =
      -2 * r * (r - 1) * (r - 2) * ((a.cherries : ℚ) - (b.cherries : ℚ)) := by
  sorry

theorem third_identifies_cherries (r : ℚ) (hr : 2 < r) (a b : Shape)
    (ha : Large a) (hb : Large b) (hn : a.leaves = b.leaves) :
    thirdCount r a = thirdCount r b ↔ a.cherries = b.cherries := by
  sorry

theorem third_order (r : ℚ) (hr : 2 < r) (a b : Shape)
    (ha : Large a) (hb : Large b) (hn : a.leaves = b.leaves) :
    thirdCount r a ≤ thirdCount r b ↔ b.cherries ≤ a.cherries := by
  sorry

theorem four_state_formula (t : Shape) (ht : Large t) :
    thirdCount 4 t = 24 * (6 * ((t.leaves : ℚ) + 1) ^ 3 -
      63 * ((t.leaves : ℚ) + 1) ^ 2 + 220 * ((t.leaves : ℚ) + 1) - 251 -
      2 * (t.cherries : ℚ)) := by
  sorry

end FirstShapeChallenge
