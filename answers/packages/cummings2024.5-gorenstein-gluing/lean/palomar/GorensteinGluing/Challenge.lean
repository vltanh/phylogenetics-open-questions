import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.ZMod.Defs

/-! Independent Challenge; definitions and theorem signatures copied exactly.
The intentional holes here are the Palomar tasks, not the supplied proofs. -/


-- BEGIN SOURCE MODULE Defs

/-!
Elementary definitions for the new part of the gluing argument.
The published identifications of a normal semigroup's canonical module and
of the sunlet degenerations are external mathematical inputs, not axioms here.
-/

namespace GorensteinGluingChallenge

/-- Elements obtained as finite sums of the displayed degree-one rays. -/
def Generated {P M : Type*} [AddCommMonoid M] (ray : P → M) (x : M) : Prop :=
  ∃ ps : List P, x = (ps.map ray).sum

/-- The translate which the normal-semigroup canonical-module theorem identifies
with interior lattice points, when `base` is the published canonical generator. -/
def CanonicalTranslate {P M : Type*} [AddCommMonoid M]
    (ray : P → M) (base x : M) : Prop :=
  ∃ r : M, Generated ray r ∧ x = base + r

/-- A source block has a nonnegative bidegree, positive in total degree. -/
structure Bigrading (M : Type*) [AddCommMonoid M] where
  zero : M →+ ℕ
  one : M →+ ℕ
  positive : ∀ x : M, zero x + one x = 0 → x = 0

namespace Bigrading

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

def total (d : Bigrading M) (x : M) : ℕ := d.zero x + d.one x

def Compatible (d : Bigrading M) (e : Bigrading N) (p : M × N) : Prop :=
  d.zero p.1 = e.zero p.2 ∧ d.one p.1 = e.one p.2

def ShiftedFiber (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (p : M × N) : Prop :=
  ∃ x : M, ∃ y : N, p = (u + x, v + y) ∧ d.Compatible e p

/-- The explicit additive condition for one translate to generate this module.
This is not a definition or replacement of the ring-theoretic Gorenstein property. -/
def GeneratedByOne (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) : Prop :=
  ∃ z : M × N, d.ShiftedFiber e u v z ∧
    ∀ p : M × N, d.ShiftedFiber e u v p →
      ∃ r : M × N, d.Compatible e r ∧ p = z + r

end Bigrading

/-- State-one degree of a canonical block generator at this port. -/
def canonicalOne (special : Bool) : ℕ := if special then 4 else 3

/-- The complete port condition after one degree-one ray is added at each end. -/
def PortCompatible (s t a b : Bool) : Prop :=
  canonicalOne s + a.toNat = canonicalOne t + b.toNat

/-- Allowed label pairs: equality on a matched edge; forced 0 at a special
endpoint and 1 at a balanced endpoint on a mismatched edge. -/
def PortRule (s t a b : Bool) : Prop :=
  if s = t then a = b
  else if s then a = false ∧ b = true
  else a = true ∧ b = false

/-- The degree-eight numerator of the actual seven-leaf counterexample. -/
noncomputable def gluedNumerator : Polynomial ℤ :=
  1 + 49 * Polynomial.X + 675 * Polynomial.X ^ 2 +
  3475 * Polynomial.X ^ 3 + 7630 * Polynomial.X ^ 4 +
  7534 * Polynomial.X ^ 5 + 3310 * Polynomial.X ^ 6 +
  590 * Polynomial.X ^ 7 + 32 * Polynomial.X ^ 8

/-- Equality of a polynomial's coefficients with their reflection about degree 8. -/
def SymmetricEight (p : Polynomial ℤ) : Prop :=
  ∀ i : Fin 9, p.coeff i.val = p.coeff (8 - i.val)

end GorensteinGluingChallenge

-- BEGIN SOURCE MODULE Atoms

namespace GorensteinGluingChallenge

variable {P M : Type*} [AddCommMonoid M]

/-- A sum of unit-degree rays has degree equal to its list length. -/
theorem degree_ray_sum (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) (ps : List P) :
    d (ps.map ray).sum = ps.length := by
  sorry

theorem generated_degree_zero (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) {x : M}
    (hx : Generated ray x) (hd : d x = 0) : x = 0 := by
  sorry

theorem generated_degree_one (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) {x : M}
    (hx : Generated ray x) (hd : d x = 1) : ∃ p, x = ray p := by
  sorry

theorem canonical_at_six (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) (base : M) (hbase : d base = 6)
    {x : M} (hx : CanonicalTranslate ray base x) (hd : d x = 6) :
    x = base := by
  sorry

theorem canonical_at_seven (d : M →+ ℕ) (ray : P → M)
    (hray : ∀ p, d (ray p) = 1) (base : M) (hbase : d base = 6)
    {x : M} (hx : CanonicalTranslate ray base x) (hd : d x = 7) :
    ∃ p, x = base + ray p := by
  sorry

theorem translated_ray_injective [IsLeftCancelAdd M] (ray : P → M)
    (hinj : Function.Injective ray) (base : M) :
    Function.Injective (fun p => base + ray p) := by
  sorry

theorem port_rule_iff (s t a b : Bool) :
    PortCompatible s t a b ↔ PortRule s t a b := by
  sorry

theorem canonical_port_match_iff (s t : Bool) :
    canonicalOne s = canonicalOne t ↔ s = t := by
  sorry

theorem mismatched_port_obstruction (s t : Bool) (h : s ≠ t) :
    canonicalOne s ≠ canonicalOne t := by
  sorry

end GorensteinGluingChallenge

-- BEGIN SOURCE MODULE ShiftedFiber

namespace GorensteinGluingChallenge.Bigrading

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- Matching canonical bidegrees give a principal translate, constructively. -/
theorem matched_shift_principal (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (h0 : d.zero u = e.zero v) (h1 : d.one u = e.one v) :
    d.GeneratedByOne e u v := by
  sorry

theorem mismatch_lower (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    {p : M × N} (hp : d.ShiftedFiber e u v p) :
    7 ≤ d.total p.1 := by
  sorry

theorem mismatch_minimum_iff (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    (x : M) (y : N) (hc : d.Compatible e (u + x, v + y)) :
    d.total (u + x) = 7 ↔
      d.zero x = 0 ∧ d.one x = 1 ∧ e.zero y = 1 ∧ e.one y = 0 := by
  sorry

theorem mismatch_minimum_point (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    (x : M) (y : N) (hx0 : d.zero x = 0) (hx1 : d.one x = 1)
    (hy0 : e.zero y = 1) (hy1 : e.one y = 0) :
    d.ShiftedFiber e u v (u + x, v + y) ∧ d.total (u + x) = 7 := by
  sorry

theorem two_minima_not_principal (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (k : ℕ)
    (hlower : ∀ z : M × N, d.ShiftedFiber e u v z → k ≤ d.total z.1)
    (p q : M × N) (hp : d.ShiftedFiber e u v p)
    (hq : d.ShiftedFiber e u v q) (hpdeg : d.total p.1 = k)
    (hqdeg : d.total q.1 = k) (hne : p ≠ q) :
    ¬d.GeneratedByOne e u v := by
  sorry

theorem mismatch_not_principal [IsLeftCancelAdd M]
    (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (hu0 : d.zero u = 3) (hu1 : d.one u = 3)
    (hv0 : e.zero v = 2) (hv1 : e.one v = 4)
    (x₀ x₁ : M) (y : N)
    (hx₀0 : d.zero x₀ = 0) (hx₀1 : d.one x₀ = 1)
    (hx₁0 : d.zero x₁ = 0) (hx₁1 : d.one x₁ = 1)
    (hy0 : e.zero y = 1) (hy1 : e.one y = 0) (hne : x₀ ≠ x₁) :
    ¬d.GeneratedByOne e u v := by
  sorry

end GorensteinGluingChallenge.Bigrading

-- BEGIN SOURCE MODULE Parity

/-!
# Boundary parity on arbitrary finite trees

A tree is built by repeatedly attaching a new leaf to an existing vertex.  This
is an actual tree representation, not a hypothesis about an incidence rank.
The new vertex and edge get index zero; old indices are shifted by `Fin.succ`.
All maps and the inverse solution are explicit.  The intermediate arguments
hold over every additive commutative group; the counting statements use ZMod 2.
-/

namespace GorensteinGluingChallenge

open scoped BigOperators

/-- `LeafTree n` has `n` edges and `n+1` vertices. -/
inductive LeafTree : ℕ → Type
  | root : LeafTree 0
  | attach {n : ℕ} (tree : LeafTree n) (parent : Fin (n + 1)) : LeafTree (n + 1)

section Additive

variable {A : Type*} [AddCommGroup A]

/-- A load supported at one vertex. -/
def vertexLoad {n : ℕ} (p : Fin n) (z : A) (v : Fin n) : A :=
  if v = p then z else 0

@[simp] theorem sum_vertexLoad {n : ℕ} (p : Fin n) (z : A) :
    (∑ v : Fin n, vertexLoad p z v) = z := by
  sorry

def treeIncidence {n : ℕ} (T : LeafTree n) :
    (Fin n → A) → (Fin (n + 1) → A) :=
  match T with
  | .root => fun _ _ => 0
  | .attach U p => fun x =>
      Fin.cons (x 0)
        (fun v => treeIncidence U (Fin.tail x) v - vertexLoad p (x 0) v)

/-- Leaf elimination solves incidence equations whenever their sum is zero. -/
def treeSolve {n : ℕ} (T : LeafTree n) :
    (Fin (n + 1) → A) → (Fin n → A) :=
  match T with
  | .root => fun _ i => Fin.elim0 i
  | .attach U p => fun b =>
      Fin.cons (b 0)
        (treeSolve U (fun v => b v.succ + vertexLoad p (b 0) v))

/-- Every incidence vector sums to zero, over an arbitrary additive group. -/
theorem treeIncidence_sum {n : ℕ} (T : LeafTree n) (x : Fin n → A) :
    (∑ v : Fin (n + 1), treeIncidence T x v) = 0 := by
  sorry

theorem treeIncidence_injective {n : ℕ} (T : LeafTree n) :
    Function.Injective (treeIncidence T : (Fin n → A) → (Fin (n + 1) → A)) := by
  sorry

theorem treeIncidence_solve {n : ℕ} (T : LeafTree n) (b : Fin (n + 1) → A)
    (hb : (∑ v, b v) = 0) :
    treeIncidence T (treeSolve T b) = b := by
  sorry

theorem treeIncidence_image_iff {n : ℕ} (T : LeafTree n) (b : Fin (n + 1) → A) :
    (∃ x, treeIncidence T x = b) ↔ (∑ v, b v) = 0 := by
  sorry

def freeLoad {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (y : Fin m → A) (v : Fin (n + 1)) : A :=
  ∑ j : Fin m, if v = attachment j then y j else 0

@[simp] theorem sum_freeLoad {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (y : Fin m → A) :
    (∑ v : Fin (n + 1), freeLoad attachment y v) = ∑ j : Fin m, y j := by
  sorry

def BoundarySolutions {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A) :=
  { z : (Fin n → A) × (Fin m → A) //
    ∀ v, treeIncidence T z.1 v + freeLoad attachment z.2 v = bias v }

/-- The sole compatibility condition on free ports. -/
def FreeParity {n m : ℕ} (bias : Fin (n + 1) → A) :=
  { y : Fin m → A // (∑ j, y j) = ∑ v, bias v }

instance boundarySolutionsFintype [Fintype A] [DecidableEq A] {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A) :
    Fintype (BoundarySolutions T attachment bias) := by
  unfold BoundarySolutions
  infer_instance

instance freeParityFintype [Fintype A] [DecidableEq A] {n m : ℕ}
    (bias : Fin (n + 1) → A) : Fintype (FreeParity (m := m) bias) := by
  unfold FreeParity
  infer_instance

/-- Sum conservation is necessary for a boundary assignment. -/
theorem boundary_sum {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A)
    (x : Fin n → A) (y : Fin m → A)
    (h : ∀ v, treeIncidence T x v + freeLoad attachment y v = bias v) :
    (∑ j, y j) = ∑ v, bias v := by
  sorry

theorem solveBoundary {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → A)
    (y : Fin m → A) (hy : (∑ j, y j) = ∑ v, bias v) :
    ∀ v, treeIncidence T
      (treeSolve T (fun w => bias w - freeLoad attachment y w)) v +
        freeLoad attachment y v = bias v := by
  sorry

end Additive

/-- Signed incidence equals unoriented parity incidence over ZMod 2. -/
theorem bit_sub_eq_add : ∀ x y : ZMod 2, x - y = x + y := by
  sorry

theorem boundary_card_succ {n : ℕ} (T : LeafTree n) (m : ℕ)
    (attachment : Fin (m + 1) → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2) :
    Fintype.card (BoundarySolutions T attachment bias) = 2 ^ m := by
  sorry

theorem boundary_card_zero {n : ℕ} (T : LeafTree n)
    (attachment : Fin 0 → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2) :
    Fintype.card (BoundarySolutions T attachment bias) =
      if (∑ v, bias v) = 0 then 1 else 0 := by
  sorry

theorem boundary_card_of_pos {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2)
    (hm : 0 < m) :
    Fintype.card (BoundarySolutions T attachment bias) = 2 ^ (m - 1) := by
  sorry

theorem leafless_balanced_boundary_even
    (four five internal boundary special pairedSpecial : ℕ)
    (hports : 4 * four + 5 * five = 2 * internal + boundary)
    (hspecial : five = 2 * pairedSpecial + special)
    (hsub : special ≤ boundary) :
    (boundary - special) % 2 = 0 := by
  sorry

def ordinaryBoundaryCount {m : ℕ} (special : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if special j then 0 else 1

def specialBoundaryCount {m : ℕ} (special : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if special j then 1 else 0

/-- A mismatched edge fixes bit zero on its special end, one on its ordinary end. -/
def fixedBoundaryBias {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (special : Fin m → Bool) : Fin (n + 1) → ZMod 2 :=
  freeLoad attachment (fun j => if special j then 0 else 1)

/-- Every fixed boundary port has exactly one of the two kinds. -/
theorem boundary_type_counts {m : ℕ} (special : Fin m → Bool) :
    specialBoundaryCount special + ordinaryBoundaryCount special = m := by
  sorry

theorem sum_fixedBoundaryBias {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (special : Fin m → Bool) :
    (∑ v, fixedBoundaryBias attachment special v) =
      (ordinaryBoundaryCount special : ZMod 2) := by
  sorry

theorem fixed_bias_zero_of_even {n m : ℕ} (attachment : Fin m → Fin (n + 1))
    (special : Fin m → Bool) (heven : ordinaryBoundaryCount special % 2 = 0) :
    (∑ v, fixedBoundaryBias attachment special v) = 0 := by
  sorry

theorem leafless_fixed_bias_zero {n m : ℕ}
    (attachment : Fin m → Fin (n + 1)) (special : Fin m → Bool)
    (four five pairedSpecial : ℕ)
    (hports : 4 * four + 5 * five = 2 * n + m)
    (hspecial : five = 2 * pairedSpecial + specialBoundaryCount special) :
    (∑ v, fixedBoundaryBias attachment special v) = 0 := by
  sorry

theorem leafless_boundary_card {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (special : Fin m → Bool)
    (four five pairedSpecial : ℕ)
    (hports : 4 * four + 5 * five = 2 * n + m)
    (hspecial : five = 2 * pairedSpecial + specialBoundaryCount special) :
    Fintype.card (BoundarySolutions T (fun i : Fin 0 => Fin.elim0 i)
      (fixedBoundaryBias attachment special)) = 1 := by
  sorry

theorem boundary_card {n m : ℕ} (T : LeafTree n)
    (attachment : Fin m → Fin (n + 1)) (bias : Fin (n + 1) → ZMod 2) :
    Fintype.card (BoundarySolutions T attachment bias) =
      if m = 0 then (if (∑ v, bias v) = 0 then 1 else 0) else 2 ^ (m - 1) := by
  sorry

theorem free_count_decomposition {c : ℕ} (f : Fin c → ℕ) :
    (∑ i, (f i - 1)) + (Finset.univ.filter (fun i => 0 < f i)).card = ∑ i, f i := by
  sorry

theorem forest_boundary_card (c : ℕ) (n f : Fin c → ℕ)
    (T : ∀ i, LeafTree (n i))
    (attachment : ∀ i, Fin (f i) → Fin (n i + 1))
    (bias : ∀ i, Fin (n i + 1) → ZMod 2)
    (hzero : ∀ i, f i = 0 → (∑ v, bias i v) = 0) :
    Fintype.card (∀ i, BoundarySolutions (T i) (attachment i) (bias i)) =
      2 ^ ((∑ i, f i) - (Finset.univ.filter (fun i => 0 < f i)).card) := by
  sorry

end GorensteinGluingChallenge

-- BEGIN SOURCE MODULE Arithmetic

namespace GorensteinGluingChallenge

/-- Unglued-port count for a tree of four- and five-port blocks. -/
theorem block_tree_leaf_count (four five blocks leaves : ℕ)
    (hblocks : blocks = four + five) (hnonempty : 0 < blocks)
    (hports : leaves + 2 * (blocks - 1) = 4 * four + 5 * five) :
    leaves = 2 * blocks + 2 + five := by
  sorry

theorem mismatch_exponent_at_least_five (blocks five leaves components : ℕ)
    (hblocks : 2 ≤ blocks) (hfive : 1 ≤ five)
    (hleaves : leaves = 2 * blocks + 2 + five)
    (hcomponents : components ≤ blocks) :
    5 ≤ leaves - components := by
  sorry

theorem smallest_counterexample_leaves (blocks five leaves : ℕ)
    (hblocks : 2 ≤ blocks) (hfive : 1 ≤ five)
    (hleaves : leaves = 2 * blocks + 2 + five) :
    7 ≤ leaves := by
  sorry

theorem seven_leaf_count :
    4 + 5 - 2 = (7 : ℕ) ∧ 2 ^ (7 - 2) = (32 : ℕ) := by
  sorry

theorem eight_leaf_count :
    5 + 5 - 2 = (8 : ℕ) ∧ 2 ^ (8 - 2) = (64 : ℕ) := by
  sorry

theorem glued_numerator_not_symmetric : ¬SymmetricEight gluedNumerator := by
  sorry

end GorensteinGluingChallenge
