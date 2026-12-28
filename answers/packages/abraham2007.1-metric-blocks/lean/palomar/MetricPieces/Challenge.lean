module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
@[expose] public noncomputable section
namespace MetricPieces
open Finset

variable {X : Type}

structure Distance (X : Type) where
  d : X → X → ℝ
  diag : ∀ x, d x x = 0
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  pos : ∀ x y, x ≠ y → 0 < d x y

structure TreeOn (s : Finset X) (a : X → X → ℝ) : Prop where
  diag : ∀ x ∈ s, a x x = 0
  sym : ∀ x ∈ s, ∀ y ∈ s, a x y = a y x
  four : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ w ∈ s,
    a x y + a z w ≤ max (a x z + a y w) (a x w + a y z)

def Fits (m : Distance X) (s : Finset X) (L : ℝ) :=
  ∃ a, TreeOn s a ∧ ∀ x ∈ s, ∀ y ∈ s, m.d x y ≤ a x y ∧ a x y ≤ L * m.d x y

def Diameter (m : Distance X) (s : Finset X) (D : ℝ) :=
  (∃ x ∈ s, ∃ y ∈ s, m.d x y = D) ∧ ∀ x ∈ s, ∀ y ∈ s, m.d x y ≤ D

def Approx (m : Distance X) (s : Finset X) (β : ℝ) :=
  ∀ t ⊆ s, ∀ D, (∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ D) → 0 ≤ D →
    ∃ a, TreeOn t a ∧ ∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ a x y ∧ a x y ≤ m.d x y + β * D

def Separated (m : Distance X) (t : Finset X) (δ : ℝ) :=
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → δ ≤ m.d x y

structure Projection (s t : Finset X) (f : X → X) : Prop where
  sub : t ⊆ s
  maps : ∀ x ∈ s, f x ∈ t
  fix : ∀ x ∈ t, f x = x

structure Cover (m : Distance X) (s t : Finset X) (f : X → X) (r : ℝ) : Prop
    extends Projection s t f where
  inside : ∀ x ∈ s, ∀ y ∈ s, f x = f y → m.d x y < r
  outside : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y → m.d x (f x) + m.d y (f y) < r

def Packing (m : Distance X) (s : Finset X) (δ R : ℝ) :=
  ∃ t : Finset X, ∃ f : X → X, ∃ r : ℝ, Projection s t f ∧ 2 ≤ t.card ∧
    0 ≤ r ∧ Separated m t δ ∧ Separated m t (R*r) ∧
    ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y → m.d x (f x) + m.d y (f y) ≤ r

def fibre [DecidableEq X] (s : Finset X) (f : X → X) (i : X) :=
  s.filter fun x => f x = i

def join [DecidableEq X] (f : X → X) (u : X → X → ℝ) (a : X → X → X → ℝ)
    (x y : X) :=
  if f x = f y then a (f x) x y
  else a (f x) x (f x) + u (f x) (f y) + a (f y) y (f y)

end MetricPieces

namespace MetricPiecesChallenge
open MetricPieces Finset

theorem packing {X : Type} (m : Distance X) (s : Finset X) (δ R D : ℝ)
    (n : 2 ≤ s.card) (hδ : 0 < δ) (hR : 1 ≤ R) (hd : Diameter m s D)
    (budget : δ * (R+1)^(s.card-2) ≤ D) : Packing m s δ R := by
  sorry

theorem tree_join {X : Type} [DecidableEq X] (s t : Finset X) (f : X → X)
    (u : X → X → ℝ) (a : X → X → X → ℝ) (p : Projection s t f)
    (g : TreeOn t u) (q : ∀ i ∈ t, TreeOn (fibre s f i) (a i)) :
    TreeOn s (join f u a) := by
  sorry

theorem combine {X : Type} [DecidableEq X] (m : Distance X) (s t : Finset X) (f : X → X)
    (B L : ℝ) (p : Projection s t f) (g : Fits m t B)
    (q : ∀ i ∈ t, Fits m (fibre s f i) L)
    (cost : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y →
      L * (m.d x (f x) + m.d y (f y)) + B * m.d (f x) (f y) ≤ L * m.d x y) :
    Fits m s L := by
  sorry

theorem exact_join {X : Type} [DecidableEq X] (m : Distance X) (s t : Finset X)
    (f : X → X) (L : ℝ) (p : Projection s t f) (g : Fits m t L)
    (q : ∀ i ∈ t, Fits m (fibre s f i) L)
    (route : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y →
      m.d x y = m.d x (f x) + m.d y (f y) + m.d (f x) (f y)) : Fits m s L := by
  sorry

theorem spread {X : Type} (m : Distance X) (s t : Finset X) (β D δ P : ℝ)
    (h : Approx m s β) (b : 0 ≤ β) (c : 0 ≤ P) (i : t ⊆ s) (d : 0 ≤ D)
    (diam : ∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ D) (sep : Separated m t δ)
    (bound : D ≤ δ*P) : Fits m t (1 + β*P) := by
  sorry

theorem stretch (R B L r a u v : ℝ) (b : 0 ≤ B) (l : B ≤ L)
    (s : B*R ≤ L*(R-2)) (nr : 0 ≤ r)
    (cov : a ≤ r) (far : R*r ≤ u) (tri : u ≤ a + v) : L*a + B*u ≤ L*v := by
  sorry

theorem reduction {X : Type} (m : Distance X) (s : Finset X) (R B L : ℝ)
    (hR : 2 < R) (b : 0 ≤ B) (l : B ≤ L) (rate : B*R ≤ L*(R-2))
    (local_fit : ∀ t ⊆ s, ∀ δ, 0 < δ → Separated m t δ →
      (∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ δ*(R+1)^(s.card-2)) → Fits m t B) :
    Fits m s L := by
  sorry

theorem universal {X : Type} (m : Distance X) (s : Finset X) (R β : ℝ)
    (hR : 2 < R) (b : 0 ≤ β) (h : Approx m s β) :
    Fits m s ((1+β*(R+1)^(s.card-2))*R/(R-2)) := by
  sorry

theorem local_small {X : Type} (m : Distance X) (s : Finset X) (k : ℕ) (ε : ℝ)
    (n : k ≤ s.card) (h : ∀ t ⊆ s, t.card = k → Fits m t (1+ε))
    (v : Finset X) (i : v ⊆ s) (l : v.card ≤ k) : Fits m v (1+ε) := by
  sorry

theorem additive {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε)) :
    Approx m s (3*(h : ℝ)*ε) := by
  sorry

theorem local_global {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε R : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε)) (r : 2 < R) :
    Fits m s ((1+3*(h : ℝ)*ε*(R+1)^(s.card-2))*R/(R-2)) := by
  sorry

theorem rate {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ) (ε x : ℝ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h) (e : 0 ≤ ε)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t (1+ε))
    (pos : 0 < x) (small : 3*x < 1) (bound : 3*(h : ℝ)*ε ≤ x^(s.card-1)) :
    Fits m s ((1-x^2)/(1-3*x)) := by
  sorry

theorem exact_local {X : Type} (m : Distance X) (s : Finset X) (b h : ℕ)
    (hb : 2 ≤ b) (n : b+2 ≤ s.card) (enough : s.card ≤ b^h)
    (loc : ∀ t ⊆ s, t.card = b+2 → Fits m t 1) : Fits m s 1 := by
  sorry

end MetricPiecesChallenge
