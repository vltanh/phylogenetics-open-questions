import Mathlib
namespace IncrementHardness

universe u v w

noncomputable def overlap {A : Type u} (d : A → A → ℝ) (root a b : A) : ℝ :=
  (d root a + d root b - d a b) / 2

/-- Identities satisfied by the geometric realization of a finite
    nonnegatively weighted tree (after contracting zero edges).
    The ambient points include edge interiors. -/
structure Geometry (A : Type u) where
  d : A → A → ℝ
  root : A
  nonneg : ∀ a b, 0 ≤ d a b
  symm : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a c ≤ d a b + d b c
  midpoint : ∀ a b, ∃ m,
    (∀ z, d z m + d a b / 2 = max (d z a) (d z b)) ∧
    d m a = d a b / 2 ∧ d m b = d a b / 2
  prefix_formula : ∀ a b m n,
    d root a = d root m + d m a →
    d root b = d root n + d n b →
    overlap d root m n =
      min (overlap d root a b) (min (d root m) (d root n))
  overlap_min : ∀ z a b,
    min (overlap d root z a) (overlap d root z b) ≤ overlap d root a b

inductive Tag (V : Type v) (C : Type w)
  | root
  | marker (i : V)
  | literal (i : V) (b : Bool)
  | clausePoint (c : C) (k : Fin 3)

structure Instance (A : Type u) (V : Type v) (C : Type w) where
  marker : V → A
  literal : V → Bool → A
  clause : C → Fin 3 → V × Bool
  clausePoint : C → Fin 3 → A
  distinct : ∀ c, Function.Injective (fun k => (clause c k).1)

def point {A : Type u} {V : Type v} {C : Type w}
    (G : Geometry A) (I : Instance A V C) : Tag V C → A
  | .root => G.root
  | .marker i => I.marker i
  | .literal i b => I.literal i b
  | .clausePoint c k => I.clausePoint c k

def Satisfiable {V : Type v} {C : Type w} (cl : C → Fin 3 → V × Bool) : Prop :=
  ∃ a : V → Bool, ∀ c, ∃ k, a (cl c k).1 = (cl c k).2

structure Fits {A : Type u} {V : Type v} {C : Type w}
    (G : Geometry A) (I : Instance A V C) (δ : ℝ) : Prop where
  pair : ∀ i, 20 ≤ G.d (I.literal i false) (I.literal i true)
  marker_upper : ∀ i b, G.d (I.marker i) (I.literal i b) ≤ 10 + δ
  root_upper : ∀ i b, G.d G.root (I.literal i b) ≤ 11 + δ
  marker_sep : ∀ i j, i ≠ j → 2 ≤ G.d (I.marker i) (I.marker j)
  clause_upper : ∀ c j k, j ≠ k →
    G.d (I.clausePoint c j) (I.literal (I.clause c k).1 (I.clause c k).2) ≤ 11 + δ
  clause_sep : ∀ c j k, j ≠ k → 2 ≤ G.d (I.clausePoint c j) (I.clausePoint c k)

/-- Relevant entries of the one-sided input. Other entries are immaterial
    to soundness; the paper gives an explicit complete integer matrix. -/
structure Encoding {V : Type v} {C : Type w}
    (cl : C → Fin 3 → V × Bool) (L : Tag V C → Tag V C → ℝ) : Prop where
  pair : ∀ i, L (.literal i false) (.literal i true) = 20
  marker_upper : ∀ i b, L (.marker i) (.literal i b) = 6
  root_upper : ∀ i b, L .root (.literal i b) = 7
  marker_sep : ∀ i j, i ≠ j → L (.marker i) (.marker j) = 2
  clause_upper : ∀ c j k, j ≠ k →
    L (.clausePoint c j) (.literal (cl c k).1 (cl c k).2) = 7
  clause_sep : ∀ c j k, j ≠ k → L (.clausePoint c j) (.clausePoint c k) = 2

def Increment {X : Type*} (L T : X → X → ℝ) (b : ℝ) : Prop :=
  ∀ x y, L x y ≤ T x y ∧ T x y ≤ L x y + b

def Centered {X : Type*} (D T : X → X → ℝ) (e : ℝ) : Prop :=
  ∀ x y, D x y - e ≤ T x y ∧ T x y ≤ D x y + e

def clip {X : Type*} (D : X → X → ℝ) (e : ℝ) : X → X → ℝ :=
  fun x y => max 0 (D x y - e)

end IncrementHardness
