import Mathlib

/-! Independent challenge. All theorem/lemma proof obligations must be filled.
Definitions are copied exactly from the source; no solution import is used. -/

/- SOURCE MODULE: Nonsquare -/
/-!
The fresh-variable quadratic step used in the degree induction.
-/

noncomputable section
open Polynomial

namespace VistalDegreeChallenge

variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial square cannot equal `X²+a²` when `a` is nonzero. -/
theorem polynomial_sq_ne_X_sq_add {a : K} (ha : a ≠ 0) (p : K[X]) :
    p ^ 2 ≠ X ^ 2 + C (a ^ 2) := by
  sorry

/-- The same nonsquare statement in the actual rational-function field. -/
theorem ratFunc_sq_ne_X_sq_add {a : K} (ha : a ≠ 0) (r : RatFunc K) :
    r ^ 2 ≠ algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2)) := by
  sorry

/-- The quadratic whose root performs one fresh radial fold is irreducible. -/
theorem fresh_quadratic_irreducible {a : K} (ha : a ≠ 0) :
    Irreducible (X ^ 2 - C
      (algebraMap K[X] (RatFunc K) (X ^ 2 + C (a ^ 2))) : (RatFunc K)[X]) := by
  sorry

end VistalDegreeChallenge
end

/- SOURCE MODULE: BaseChange -/
/-! Purely transcendental base change for the concrete radical tower. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegreeChallenge

attribute [local instance] Polynomial.algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma ratFunc_map_X :
    algebraMap (RatFunc K) (RatFunc L) (RatFunc.X : RatFunc K) =
      (RatFunc.X : RatFunc L) := by
  sorry

/-- Adjoining a fresh variable preserves a concrete primitive generator. -/
theorem ratFunc_generator {β : L} (hgen : adjoin K {β} = ⊤) :
    adjoin (RatFunc K) {algebraMap L (RatFunc L) β} = ⊤ := by
  sorry

lemma primitive_natDegree [FiniteDimensional K L] {β : L}
    (hgen : adjoin K {β} = ⊤) :
    (minpoly K β).natDegree = Module.finrank K L := by
  sorry

lemma ratFunc_finite [FiniteDimensional K L] :
    FiniteDimensional (RatFunc K) (RatFunc L) := by
  sorry

/-- The actual minimal polynomial, not only its degree, survives fresh-variable extension. -/
theorem ratFunc_minpoly [FiniteDimensional K L] {β : L}
    (hgen : adjoin K {β} = ⊤) :
    minpoly (RatFunc K) (algebraMap L (RatFunc L) β) =
      (minpoly K β).map (algebraMap K (RatFunc K)) := by
  sorry

/-- Trace zero is retained by the same concrete base change. -/
theorem ratFunc_trace_zero [FiniteDimensional K L] {β : L}
    (hgen : adjoin K {β} = ⊤) (htrace : Algebra.trace K L β = 0) :
    Algebra.trace (RatFunc K) (RatFunc L) (algebraMap L (RatFunc L) β) = 0 := by
  sorry

end VistalDegreeChallenge
end

/- SOURCE MODULE: Primitive -/
/-!
A trace-zero element is recovered from the square of its translate by one.
This is the primitive-element step in the radial-fold degree induction.
-/

noncomputable section

open Polynomial IntermediateField Module

namespace VistalDegreeChallenge

variable {K L : Type*} [Field K] [CharZero K] [Field L]
  [Algebra K L] [FiniteDimensional K L]

/-- In characteristic zero, a trace-zero element belongs to every intermediate
field containing `(1 + b)^2`.  The proof computes the relative quadratic trace
if `b` were outside that field, and then uses transitivity of trace. -/
theorem mem_of_trace_zero_of_translate_sq_mem (b : L)
    (hb : Algebra.trace K L b = 0) (F : IntermediateField K L)
    (hsq : (1 + b) ^ 2 ∈ F) : b ∈ F := by
  sorry

/-- Translating a trace-zero element by one and squaring preserves its simple
field extension.  In particular, the translate-square remains primitive. -/
theorem adjoin_translate_sq_eq (b : L) (hb : Algebra.trace K L b = 0) :
    K⟮(1 + b) ^ 2⟯ = K⟮b⟯ := by
  sorry

/-- The form used at each step of the concrete radical tower. -/
theorem adjoin_translate_sq_eq_top (b : L) (hb : Algebra.trace K L b = 0)
    (hgen : K⟮b⟯ = ⊤) : K⟮(1 + b) ^ 2⟯ = ⊤ := by
  sorry

end VistalDegreeChallenge

end

/- SOURCE MODULE: RadicalStep -/
/-! A concrete fresh-variable radical doubles the degree of a trace-zero primitive element. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegreeChallenge

attribute [local instance] Polynomial.algebra

def freshPolynomial {L : Type*} [Field L] (a : L) : (RatFunc L)[X] :=
  X ^ 2 - C (algebraMap L[X] (RatFunc L) (X ^ 2 + C (a ^ 2)))

lemma freshPolynomial_monic {L : Type*} [Field L] (a : L) :
    (freshPolynomial a).Monic := by
  sorry

lemma freshPolynomial_natDegree {L : Type*} [Field L] (a : L) :
    (freshPolynomial a).natDegree = 2 := by
  sorry

lemma freshPolynomial_irreducible {L : Type*} [Field L] [CharZero L]
    {a : L} (ha : a ≠ 0) : Irreducible (freshPolynomial a) := by
  sorry

lemma fresh_root_sq {L : Type*} [Field L] (a : L) :
    (AdjoinRoot.root (freshPolynomial a)) ^ 2 =
      algebraMap (RatFunc L) (AdjoinRoot (freshPolynomial a))
        (algebraMap L[X] (RatFunc L) (X ^ 2 + C (a ^ 2))) := by
  sorry

lemma fresh_root_finrank {L : Type*} [Field L] (a : L) :
    Module.finrank (RatFunc L) (AdjoinRoot (freshPolynomial a)) = 2 := by
  sorry

lemma fresh_root_trace {L : Type*} [Field L] (a : L) :
    Algebra.trace (RatFunc L) (AdjoinRoot (freshPolynomial a))
      (AdjoinRoot.root (freshPolynomial a)) = 0 := by
  sorry

/-- Membership in a generated field transports through a tower homomorphism. -/
lemma mapped_generator_mem {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    {β : L} (hgen : adjoin K {β} = ⊤) (F : IntermediateField K M)
    (hβ : algebraMap L M β ∈ F) (x : L) : algebraMap L M x ∈ F := by
  sorry

section Step

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] [FiniteDimensional K L] (β : L)
    [Fact (Irreducible (freshPolynomial (1 + β)))]

local notation "M" => RatFunc L
local notation "B" => RatFunc K
local notation "N" => AdjoinRoot (freshPolynomial (1 + β))
local notation "α" => AdjoinRoot.root (freshPolynomial (1 + β))
local notation "η" => algebraMap L M β

lemma radical_step_generator (hgen : adjoin K {β} = ⊤)
    (htrace : Algebra.trace K L β = 0) : adjoin B {α} = ⊤ := by
  sorry

lemma radical_step_finrank : Module.finrank B N = 2 * Module.finrank K L := by
  sorry

lemma radical_step_trace : Algebra.trace B N α = 0 := by
  sorry

theorem radical_step_degree (hgen : adjoin K {β} = ⊤)
    (htrace : Algebra.trace K L β = 0) :
    (minpoly B α).natDegree = 2 * Module.finrank K L := by
  sorry

end Step
end VistalDegreeChallenge
end

/- SOURCE MODULE: Tower -/
/-! The explicit nested-radical tower, with no degree-growth hypotheses. -/

noncomputable section
open Polynomial IntermediateField
open scoped RatFunc

namespace VistalDegreeChallenge

attribute [local instance] Polynomial.algebra

structure RadicalStage where
  K : Type
  L : Type
  [fieldK : Field K]
  [fieldL : Field L]
  [charK : CharZero K]
  [charL : CharZero L]
  [algebra : Algebra K L]
  [finite : FiniteDimensional K L]
  generator : L
  generates : adjoin K {generator} = ⊤
  trace_zero : Algebra.trace K L generator = 0

namespace RadicalStage

attribute [instance] fieldK fieldL charK charL algebra finite

lemma shift_ne_zero (S : RadicalStage) : 1 + S.generator ≠ 0 := by
  sorry

def initial : RadicalStage := by
  let A := RatFunc ℂ
  let a : A := RatFunc.X
  letI : Fact (Irreducible (freshPolynomial a)) :=
    ⟨freshPolynomial_irreducible RatFunc.X_ne_zero⟩
  let N := AdjoinRoot (freshPolynomial a)
  letI : Field N := AdjoinRoot.instField
  letI : CharZero N := charZero_of_injective_ringHom (algebraMap (RatFunc A) N).injective
  letI : FiniteDimensional (RatFunc A) N := (freshPolynomial_monic a).finite_adjoinRoot
  exact
    { K := RatFunc A
      L := N
      fieldK := inferInstance
      fieldL := inferInstance
      charK := inferInstance
      charL := inferInstance
      algebra := inferInstance
      finite := inferInstance
      generator := AdjoinRoot.root (freshPolynomial a)
      generates := IntermediateField.adjoin_root_eq_top _
      trace_zero := fresh_root_trace a }

def advance (S : RadicalStage) : RadicalStage := by
  letI : Fact (Irreducible (freshPolynomial (1 + S.generator))) :=
    ⟨freshPolynomial_irreducible S.shift_ne_zero⟩
  let N := AdjoinRoot (freshPolynomial (1 + S.generator))
  letI : FiniteDimensional (RatFunc S.K) (RatFunc S.L) := ratFunc_finite
  letI : FiniteDimensional (RatFunc S.L) N :=
    (freshPolynomial_monic (1 + S.generator)).finite_adjoinRoot
  letI : Field N := AdjoinRoot.instField
  letI : CharZero N := charZero_of_injective_ringHom (algebraMap (RatFunc S.L) N).injective
  letI : FiniteDimensional (RatFunc S.K) N :=
    FiniteDimensional.trans (RatFunc S.K) (RatFunc S.L) N
  exact
    { K := RatFunc S.K
      L := N
      fieldK := inferInstance
      fieldL := inferInstance
      charK := inferInstance
      charL := inferInstance
      algebra := inferInstance
      finite := inferInstance
      generator := AdjoinRoot.root (freshPolynomial (1 + S.generator))
      generates := radical_step_generator S.generator S.generates S.trace_zero
      trace_zero := radical_step_trace S.generator }

lemma initial_finrank : Module.finrank initial.K initial.L = 2 := by
  sorry

lemma advance_finrank (S : RadicalStage) :
    Module.finrank S.advance.K S.advance.L = 2 * Module.finrank S.K S.L := by
  sorry

end RadicalStage

def radicalTower : ℕ → RadicalStage
  | 0 => RadicalStage.initial
  | n + 1 => (radicalTower n).advance

/-- At depth n there are n+2 independent coordinate variables and exactly 2^(n+1) sheets. -/
theorem radicalTower_finrank (n : ℕ) :
    Module.finrank (radicalTower n).K (radicalTower n).L = 2 ^ (n + 1) := by
  sorry

/-- Exact algebraic degree of the concrete radical describing the genuine wavefront. -/
theorem radicalTower_minimal_degree (n : ℕ) :
    (minpoly (radicalTower n).K (radicalTower n).generator).natDegree = 2 ^ (n + 1) := by
  sorry

/-- Every nonzero polynomial equation for the same branch has at least this degree. -/
theorem radicalTower_annihilator_degree (n : ℕ)
    (p : (radicalTower n).K[X]) (hp : p ≠ 0)
    (hroot : aeval (radicalTower n).generator p = 0) :
    2 ^ (n + 1) ≤ p.natDegree := by
  sorry

end VistalDegreeChallenge
end

/- SOURCE MODULE: Geometry -/
/-! Elementary metric calculations for the explicit cubical corridor. -/

noncomputable section
namespace VistalDegreeChallenge

def norm2 (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

lemma norm2_nonneg (x y : ℝ) : 0 ≤ norm2 x y := by
  sorry

lemma norm2_sq (x y : ℝ) : norm2 x y ^ 2 = x ^ 2 + y ^ 2 := by
  sorry

lemma norm2_pos {x y : ℝ} (hx : 0 < x) : 0 < norm2 x y := by
  sorry

lemma dot_le_norm2 (a b c d : ℝ) :
    a * c + b * d ≤ norm2 a b * norm2 c d := by
  sorry

lemma norm2_triangle (a b c d : ℝ) :
    norm2 (a + c) (b + d) ≤ norm2 a b + norm2 c d := by
  sorry

lemma norm2_scale {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    norm2 (s * a) (s * b) = s * norm2 a b := by
  sorry

/-- Folding a normal two-plane to its radial half-line does not increase a segment. -/
theorem radial_fold_nonexpanding (a b c d w : ℝ) :
    Real.sqrt ((norm2 a b - norm2 c d) ^ 2 + w) ≤
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2 + w) := by
  sorry

/-- Endpoint-capped folding maps the whole new cube into the required finite collar. -/
theorem capped_radial_fold_nonexpanding (a b c d r w : ℝ) :
    Real.sqrt ((min (norm2 a b) r - min (norm2 c d) r) ^ 2 + w) ≤
      Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2 + w) := by
  sorry

theorem capped_radial_fold_range {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    0 ≤ min (norm2 a b) r ∧ min (norm2 a b) r ≤ r := by
  sorry

theorem capped_radial_section_inverse {r ρ : ℝ} (hr : 0 < r)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ r) (a b : ℝ) (hendpoint : norm2 a b = r) :
    min (norm2 ((ρ / r) * a) ((ρ / r) * b)) r = ρ := by
  sorry

/-- A radial section is exactly isometric along a fixed ray. -/
theorem radial_section_exact (a b s t : ℝ) :
    norm2 ((s - t) * a) ((s - t) * b) = |s - t| * norm2 a b := by
  sorry

/-- Canonical ray sections remain inside the original coordinate rectangle. -/
theorem ray_section_in_cube {a b s : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ s * a ∧ s * a ≤ 1 ∧ 0 ≤ s * b ∧ s * b ≤ 1 := by
  sorry

def reverseFoldScale (r t : ℝ) : ℝ := (t * (1 + r) - 1) / r

theorem reverse_fold_before {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hcut : t ≤ 1 / (1 + r)) :
    0 ≤ t * (1 + r) ∧ t * (1 + r) ≤ 1 := by
  sorry

theorem reverse_fold_after {r t : ℝ} (hr : 0 < r)
    (hcut : 1 / (1 + r) ≤ t) (ht : t ≤ 1) :
    0 ≤ reverseFoldScale r t ∧ reverseFoldScale r t ≤ 1 ∧
      1 + reverseFoldScale r t * r = t * (1 + r) := by
  sorry

/-- On the collar part the piecewise inverse fold preserves the exact normal length. -/
theorem reverse_fold_normal_length {r : ℝ} (hr : 0 < r)
    (a b s t : ℝ) (hendpoint : norm2 a b = r) :
    norm2 ((reverseFoldScale r s - reverseFoldScale r t) * a)
      ((reverseFoldScale r s - reverseFoldScale r t) * b) =
      |s - t| * (1 + r) := by
  sorry

theorem retained_coordinate_bounds {a t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ t * a ∧ t * a ≤ 1 := by
  sorry

def radius (x y : ℝ) : List ℝ → ℝ
  | [] => norm2 x y
  | a :: as => norm2 (1 + radius x y as) a

lemma radius_nonneg (x y : ℝ) (ys : List ℝ) : 0 ≤ radius x y ys := by
  sorry

lemma radius_pos_of_x_pos {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    0 < radius x y ys := by
  sorry

/-- A position in one transverse cube; retained coordinates specify its index. -/
structure CorridorPosition where
  retained : List ℝ
  x : ℝ
  y : ℝ

def CorridorPosition.Valid (p : CorridorPosition) : Prop :=
  (∀ a ∈ p.retained, 0 ≤ a ∧ a ≤ 1) ∧
    0 ≤ p.x ∧ p.x ≤ 1 ∧ 0 ≤ p.y ∧ p.y ≤ 1

/-- Reverse every fold with its actual crossing time, rather than drawing a ray to
the virtual endpoint outside a unit cube. -/
def unfoldedPosition (x y : ℝ) : List ℝ → ℝ → CorridorPosition
  | [], t => ⟨[], t * x, t * y⟩
  | a :: as, t => by
      classical
      exact if t * (1 + radius x y as) ≤ 1 then
        ⟨[], t * (1 + radius x y as), t * a⟩
      else
        let p := unfoldedPosition x y as (reverseFoldScale (radius x y as) t)
        ⟨t * a :: p.retained, p.x, p.y⟩

theorem unfoldedPosition_zero (x y : ℝ) (ys : List ℝ) :
    unfoldedPosition x y ys 0 = ⟨[], 0, 0⟩ := by
  sorry

theorem unfoldedPosition_one {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    unfoldedPosition x y ys 1 = ⟨ys, x, y⟩ := by
  sorry

/-- The complete recursively reconstructed path stays in actual unit cubes. -/
theorem unfoldedPosition_valid {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (unfoldedPosition x y ys t).Valid := by
  sorry

lemma norm2_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    norm2 x y ≤ x + y := by
  sorry

/-- The whole positive graph lies strictly inside the height coordinate of the terminal cube. -/
theorem radius_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a < 1) :
    radius x y ys < 2 * ((ys.length : ℝ) + 1) := by
  sorry

def edgeCost (b c r z u : ℝ) : ℝ := norm2 b (u + c) + norm2 r (z - u)

def crossing (b c r z : ℝ) : ℝ := (b * z - c * r) / (b + r)

lemma edgeCost_lower (b c r z u : ℝ) :
    norm2 (b + r) (z + c) ≤ edgeCost b c r z u := by
  sorry

theorem crossing_nonneg_iff {b c r z : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    0 ≤ crossing b c r z ↔ c * r ≤ b * z := by
  sorry

theorem crossing_le_height {b c r z : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    crossing b c r z ≤ z := by
  sorry

theorem edgeCost_at_crossing {b c r z : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    edgeCost b c r z (crossing b c r z) = norm2 (b + r) (z + c) := by
  sorry

/-- When the unconstrained crossing lies below the shared edge, its lower endpoint minimizes. -/
theorem edgeCost_min_at_zero {b c r z : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hr : 0 < r) (hz : 0 ≤ z)
    (hside : b * z ≤ c * r) (u : ℝ) (hu : 0 ≤ u) :
    edgeCost b c r z 0 ≤ edgeCost b c r z u := by
  sorry

end VistalDegreeChallenge
end

/- SOURCE MODULE: Main -/
/-!
Concrete cube attachments and the combined metric/algebraic boundary certificate.
General CAT(0) convex gluing and analytic-germ interpretation are cited background.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace VistalDegreeChallenge

/-- Coordinates of C_i: one height, i+1 retained y-coordinates, and the current x-coordinate. -/
structure CubePoint (i : ℕ) where
  height : ℝ
  tangent : Fin (i + 1) → ℝ
  normal : ℝ

def cubeSquaredDistance {i : ℕ} (p q : CubePoint i) : ℝ :=
  (p.height - q.height) ^ 2 +
    (∑ j, (p.tangent j - q.tangent j) ^ 2) + (p.normal - q.normal) ^ 2

def inCube {i : ℕ} (p : CubePoint i) : Prop :=
  0 ≤ p.height ∧ p.height ≤ 1 ∧
  (∀ j, 0 ≤ p.tangent j ∧ p.tangent j ≤ 1) ∧
  0 ≤ p.normal ∧ p.normal ≤ 1

def outgoingFace {i : ℕ} (z : ℝ) (ys : Fin (i + 1) → ℝ) : CubePoint i :=
  ⟨z, ys, 1⟩

def incomingFace {i : ℕ} (z : ℝ) (ys : Fin (i + 1) → ℝ) : CubePoint (i + 1) :=
  ⟨z, Fin.snoc ys 0, 0⟩

/-- The actual attaching map preserves the Euclidean metric on the full shared face. -/
theorem attachment_isometric {i : ℕ} (z z' : ℝ)
    (ys ys' : Fin (i + 1) → ℝ) :
    cubeSquaredDistance (outgoingFace z ys) (outgoingFace z' ys') =
      cubeSquaredDistance (incomingFace z ys) (incomingFace z' ys') := by
  sorry

theorem attachment_in_cubes {i : ℕ} {z : ℝ} {ys : Fin (i + 1) → ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hys : ∀ j, 0 ≤ ys j ∧ ys j ≤ 1) :
    inCube (outgoingFace z ys) ∧ inCube (incomingFace z ys) := by
  sorry

def cubeDimensions (k : ℕ) : List ℕ := [3, 3] ++ (List.range (k + 1)).map (· + 3)

theorem cube_count (k : ℕ) : (cubeDimensions k).length = k + 3 := by
  sorry

theorem cube_max_dimension (k : ℕ) :
    k + 3 ∈ cubeDimensions k ∧ ∀ d ∈ cubeDimensions k, d ≤ k + 3 := by
  sorry

def boundaryHeight (x y : ℝ) (ys : List ℝ) : ℝ :=
  radius x y ys / (4 * ((ys.length : ℝ) + 2))

def sourceOffset (k : ℕ) : ℝ := 1 / (8 * ((k : ℝ) + 2))

lemma radius_positive {x y : ℝ} (hx : 0 < x) (ys : List ℝ) :
    0 < radius x y ys := by
  sorry

theorem graph_inside_cube {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (ys : List ℝ)
    (hys : ∀ a ∈ ys, 0 ≤ a ∧ a < 1) :
    0 < boundaryHeight x y ys ∧ boundaryHeight x y ys < (1 / 2 : ℝ) := by
  sorry

theorem boundary_source_equation (x y : ℝ) (ys : List ℝ) :
    (1 / 2 : ℝ) * boundaryHeight x y ys =
      sourceOffset ys.length * radius x y ys := by
  sorry

theorem source_offset_positive (k : ℕ) : 0 < sourceOffset k := by
  sorry

/-- The rational source coordinates have perpendicular distance exactly one half. -/
theorem rational_source_normal_distance : norm2 (3 / 10) (2 / 5) = (1 / 2 : ℝ) := by
  sorry

theorem boundary_crossing_zero (x y : ℝ) (ys : List ℝ) :
    crossing (1 / 2) (sourceOffset ys.length) (radius x y ys)
      (boundaryHeight x y ys) = 0 := by
  sorry

/-- Every point strictly above the graph crosses the relative interior of the shared edge. -/
theorem above_boundary_crossing {x y z : ℝ} (hx : 0 < x) (ys : List ℝ)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (habove : boundaryHeight x y ys < z) :
    0 < crossing (1 / 2) (sourceOffset ys.length) (radius x y ys) z ∧
      crossing (1 / 2) (sourceOffset ys.length) (radius x y ys) z < 1 := by
  sorry

/-- At or below the graph, the source-edge lower endpoint is an exact minimizer. -/
theorem below_boundary_minimizer {x y z : ℝ} (hx : 0 < x) (ys : List ℝ)
    (hz0 : 0 ≤ z) (hbelow : z ≤ boundaryHeight x y ys) (t : ℝ) (ht : 0 ≤ t) :
    edgeCost (1 / 2) (sourceOffset ys.length) (radius x y ys) z 0 ≤
      edgeCost (1 / 2) (sourceOffset ys.length) (radius x y ys) z t := by
  sorry

/-- The new geometric and algebraic certificates for every member of the cube family. -/
theorem explicit_vistal_certificate (k : ℕ) :
    (cubeDimensions k).length = k + 3 ∧
    (k + 3 ∈ cubeDimensions k ∧ ∀ d ∈ cubeDimensions k, d ≤ k + 3) ∧
    (minpoly (radicalTower k).K (radicalTower k).generator).natDegree = 2 ^ (k + 1) ∧
    (∀ p : (radicalTower k).K[X], p ≠ 0 →
      aeval (radicalTower k).generator p = 0 → 2 ^ (k + 1) ≤ p.natDegree) := by
  sorry

theorem degrees_unbounded (bound : ℕ) :
    ∃ k, bound < (minpoly (radicalTower k).K (radicalTower k).generator).natDegree := by
  sorry

end VistalDegreeChallenge
end
