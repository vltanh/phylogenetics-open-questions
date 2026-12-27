module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
@[expose] public noncomputable section
namespace ExcessFlow
open Finset

variable {V A I P B : Type}

structure Network (V A : Type) where
  tail : A → V
  head : A → V
  cap : A → ℝ
  nn : ∀ a, 0 ≤ cap a

structure UnitFlow [Fintype A] (G : Network V A) (x y : V) (f : A → ℝ) : Prop where
  valid : ∀ a, 0 ≤ f a ∧ f a ≤ G.cap a
  balance : ∀ p : V → ℝ, (∑ a, f a * (p (G.tail a) - p (G.head a))) = p x - p y

def boundary [Fintype A] (G : Network V A) (flag : V → Bool) :=
  ∑ a, if flag (G.tail a) = true ∧ flag (G.head a) = false then G.cap a else 0

def leaks [Fintype A] [DecidableEq I] (G : Network V A) (owner : V → I)
    (i : I) (f : A → ℝ) :=
  ∑ a, if owner (G.tail a) = i ∧ owner (G.head a) ≠ i then f a else 0

def mixed [DecidableEq P] (bag s : Finset P) : ℕ :=
  if (bag ∩ s).Nonempty ∧ (bag \ s).Nonempty then 1 else 0

def cost [DecidableEq P] [Fintype B] (bags : B → Finset P) (s : Finset P) :=
  ∑ v, mixed (bags v) s

structure Least [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (term colour side : Finset P) : Prop where
  agrees : side ∩ term = colour
  optimal : ∀ t, t ∩ term = colour → cost bags side ≤ cost bags t
  minimal : ∀ t, t ∩ term = colour → cost bags t ≤ cost bags side → side ⊆ t

def harmonic (m : ℕ) := ∑ i ∈ range m, (1:ℝ)/(i+1)

def score (m r : ℕ) (near far : ℕ → ℕ) :=
  ∑ i ∈ range m, if near i ≤ r ∧ r < far i then
    (1:ℝ)/(((range m).filter (fun j => near j ≤ r)).card : ℝ) else 0

def cuts {K : Type} [DecidableEq K] (s : Finset K) (x y : K) :=
  (x ∈ s ∧ y ∉ s) ∨ (y ∈ s ∧ x ∉ s)

end ExcessFlow

namespace ExcessFlowChallenge
open ExcessFlow Finset

theorem escape {V A I : Type} [Fintype A] [DecidableEq I] (G : Network V A)
    (flag : V → Bool) (owner : V → I) (i : I) (x y : V) (f : A → ℝ)
    (u : UnitFlow G x y f) (ox : owner x = i) (hx : flag x = true)
    (hy : flag y = false) :
    1 ≤ leaks G owner i f +
      ∑ a, if owner (G.tail a) = i then
        (if flag (G.tail a) = true ∧ flag (G.head a) = false then G.cap a else 0)
      else 0 := by
  sorry

theorem charge {V A I : Type} [Fintype A] [Fintype I] [DecidableEq I]
    (G : Network V A) (flag : V → Bool) (owner : V → I) (x y : I → V)
    (f : I → A → ℝ) (u : ∀ i, UnitFlow G (x i) (y i) (f i))
    (ox : ∀ i, owner (x i) = i) (hx : ∀ i, flag (x i) = true)
    (hy : ∀ i, flag (y i) = false)
    (limit : 2 * ∑ i, leaks G owner i (f i) ≤ (Fintype.card I : ℝ)) :
    (Fintype.card I : ℝ) ≤ 2 * boundary G flag := by
  sorry

theorem leak_budget {I E : Type} [Fintype I] [Fintype E] (u : I → ℝ)
    (z : E → ℝ) (inc : I → E → ℝ)
    (out : ∀ i, u i ≤ ∑ e, inc i e)
    (ends : ∀ e, ∑ i, inc i e ≤ 2 * z e) (light : ∀ e, z e ≤ 1/4)
    (tree : Fintype.card E ≤ Fintype.card I) :
    2 * ∑ i, u i ≤ (Fintype.card I : ℝ) := by
  sorry

theorem packed {V A I E : Type} [Fintype A] [Fintype I] [Fintype E] [DecidableEq I]
    (G : Network V A) (flag : V → Bool) (owner : V → I) (x y : I → V)
    (f : I → A → ℝ) (u : ∀ i, UnitFlow G (x i) (y i) (f i))
    (ox : ∀ i, owner (x i) = i) (hx : ∀ i, flag (x i) = true)
    (hy : ∀ i, flag (y i) = false)
    (z : E → ℝ) (inc : I → E → ℝ)
    (out : ∀ i, leaks G owner i (f i) ≤ ∑ e, inc i e)
    (ends : ∀ e, ∑ i, inc i e ≤ 2 * z e) (light : ∀ e, z e ≤ 1/4)
    (tree : Fintype.card E ≤ Fintype.card I) :
    (Fintype.card I : ℝ) ≤ 2 * boundary G flag := by
  sorry

theorem nested {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ⊆ d) : a ⊆ b := by
  sorry

theorem separate {P B : Type} [DecidableEq P] [Fintype B] (bags : B → Finset P)
    (t c d a b : Finset P) (ha : Least bags t c a) (hb : Least bags t d b)
    (i : c ∩ d = ∅) : a ∩ b = ∅ := by
  sorry

theorem least_exists {P B : Type} [DecidableEq P] [Fintype P] [Fintype B]
    (bags : B → Finset P) (t c : Finset P) (i : c ⊆ t) :
    ∃ s, Least bags t c s := by
  sorry

theorem harmonic_bound (m d : ℕ) (near far : ℕ → ℕ)
    (sorted : Monotone near) (gap : ∀ i < m, far i ≤ near i + d)
    (radii : Finset ℕ) : ∑ r ∈ radii, score m r near far ≤ harmonic m * d := by
  sorry

theorem radius_total {A : Type} [Fintype A] (m : ℕ) (radii : Finset ℕ)
    (w : A → ℝ) (d : A → ℕ) (near far : A → ℕ → ℕ)
    (pos : ∀ a, 0 ≤ w a) (sorted : ∀ a, Monotone (near a))
    (gap : ∀ a, ∀ i < m, far a i ≤ near a i + d a) :
    ∑ r ∈ radii, ∑ a, w a * score m r (near a) (far a) ≤
      harmonic m * ∑ a, w a * (d a : ℝ) := by
  sorry

theorem refinement (n : ℕ) (fine raw : ℕ → ℝ)
    (base : fine n = 0) (step : ∀ i < n, fine i ≤ raw i + fine (i+1)) :
    (∑ i ∈ range n, (2:ℝ)^i * fine i) + fine 0 ≤
      2 * ∑ i ∈ range n, (2:ℝ)^i * raw i := by
  sorry

theorem dyadic (n : ℕ) (bands : ℕ → Finset ℕ) (f : ℕ → ℝ) (raw : ℕ → ℝ)
    (dis : (↑(range n) : Set ℕ).PairwiseDisjoint bands)
    (sizes : ∀ i < n, (bands i).card = 2^i)
    (good : ∀ i < n, ∃ r ∈ bands i, raw i ≤ f r ∧ ∀ j ∈ bands i, f r ≤ f j) :
    (∑ i ∈ range n, (2:ℝ)^i * raw i) ≤ ∑ j ∈ (range n).biUnion bands, f j := by
  sorry

theorem binary_step (left right pa pb a b x y : ℝ)
    (h : left + 2*pa ≤ 2*a) (k : right + 2*pb ≤ 2*b) :
    left + right + (pa+x+pb+y) + 2*((pa+x+pb+y)/2) ≤ 2*(a+b+x+y) := by
  sorry

theorem witness_price (d c q h v K : ℝ) (matching : c ≤ 2*q)
    (lengths : h + v ≤ d + q) (crossing : d-c ≤ h)
    (feasible : K ≤ h - (d-c) + 2*v) : K ≤ 6*q := by
  sorry

theorem contract {E : Type} [Fintype E] (v : ℝ) (z : E → ℝ) (r : Finset E)
    (p : 0 ≤ v) (nn : ∀ e, 0 ≤ z e) (big : ∀ e ∈ r, 1/4 ≤ z e) :
    (r.card : ℝ) ≤ 4*(v + ∑ e, z e) ∧
      v + ∑ e ∈ r, (1 + z e) ≤ 5*(v + ∑ e, z e) := by
  sorry

theorem level {J : Type} [Fintype J] (i : ℕ) (delta mass mixedCost : J → ℝ)
    (fine : ℝ) (nonneg : ∀ j, 0 ≤ mixedCost j)
    (short : ∀ j, delta j ≤ 8*(2:ℝ)^i)
    (pack : ∀ j, mixedCost j ≤ 2*mass j)
    (both : ∑ j, mass j ≤ 2*fine) :
    ∑ j, delta j * mixedCost j ≤ 32*((2:ℝ)^i * fine) := by
  sorry

theorem total {A : Type} [Fintype A] (m n : ℕ) (w : A → ℝ) (d : A → ℕ)
    (near far : A → ℕ → ℕ) (bands : ℕ → Finset ℕ) (raw fine price : ℕ → ℝ)
    (pos : ∀ a, 0 ≤ w a) (sorted : ∀ a, Monotone (near a))
    (gap : ∀ a, ∀ i < m, far a i ≤ near a i + d a)
    (dis : (↑(range n) : Set ℕ).PairwiseDisjoint bands)
    (sizes : ∀ i < n, (bands i).card = 2^i)
    (good : ∀ i < n, ∃ r ∈ bands i,
      raw i ≤ ∑ a, w a * score m r (near a) (far a) ∧
      ∀ j ∈ bands i, ∑ a, w a * score m r (near a) (far a) ≤
        ∑ a, w a * score m j (near a) (far a))
    (base : fine n = 0) (nn : 0 ≤ fine 0) (step : ∀ i < n, fine i ≤ raw i + fine (i+1))
    (stitch : ∀ i < n, price i ≤ 32*((2:ℝ)^i * fine i)) :
    ∑ i ∈ range n, price i ≤ 64 * harmonic m * ∑ a, w a * (d a : ℝ) := by
  sorry

theorem radius_two (edges vertices optimum chosen : ℕ)
    (graph : vertices ≤ edges + 1) (positive : 1 ≤ optimum) (tree : vertices = edges+1 → chosen ≤ optimum)
    (pairing : chosen ≤ 2*optimum) :
    edges + chosen + vertices ≤ 2*(edges + optimum) := by
  sorry

theorem log_harmonic (m : ℕ) (a : 1 ≤ m) :
    harmonic m ≤ 1 + Real.log m := by
  sorry

theorem logarithmic (d c q h v K r W L : ℝ) (m : ℕ)
    (q0 : 0 ≤ q) (matching : c ≤ 2*q)
    (lengths : h + v ≤ d + q) (crossing : d-c ≤ h)
    (feasible : K ≤ h - (d-c) + 2*v) (nr : 0 ≤ r) (large : r ≤ 4*K)
    (mass : W ≤ 5*K) (one : 1 ≤ m) (letters : (m : ℝ) ≤ (r+1)*(c+q+1))
    (rounding : L ≤ d - c - r + 64 * harmonic m * W) (nc : 0 ≤ c) :
    L ≤ d + 1920*q*(1 + Real.log ((24*q+1)*(3*q+1))) := by
  sorry

theorem transversal {I B : Type} [DecidableEq I] [DecidableEq B]
    (path : I → Finset B) (top : I → B) (rank : I → ℕ)
    (home : ∀ i, top i ∈ path i)
    (meet : ∀ i j, rank j ≤ rank i → ∀ b ∈ path i, b ∈ path j → top i ∈ path j)
    (pool : Finset I) :
    ∃ f : Finset I, f ⊆ pool ∧ (∀ i ∈ f, ∀ j ∈ f, i ≠ j → Disjoint (path i) (path j)) ∧
      ∀ i ∈ pool, ∃ j ∈ f, top j ∈ path i := by
  sorry

theorem hit_cost {P B : Type} [DecidableEq P] [Fintype P] [DecidableEq B] [Fintype B]
    (bags : B → Finset P) (t c s : Finset P) (a : Least bags t c s)
    (hit : Finset B)
    (sep : ∀ x ∈ c, ∀ y ∈ t, y ∉ c → ¬ Relation.ReflTransGen
      (fun u v => ∃ b ∉ hit, u ∈ bags b ∧ v ∈ bags b) x y) :
    cost bags s ≤ hit.card := by
  sorry

theorem port_charge {I B P : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    [DecidableEq P] [Fintype P] (bags : B → Finset P) (t c s : Finset P)
    (a : Least bags t c s) (path : I → Finset B) (top : I → B) (rank : I → ℕ)
    (home : ∀ i, top i ∈ path i)
    (meet : ∀ i j, rank j ≤ rank i → ∀ b ∈ path i, b ∈ path j → top i ∈ path j)
    (pool : Finset I)
    (sep : ∀ hit : Finset B, (∀ i ∈ pool, ∃ b ∈ hit, b ∈ path i) →
      ∀ x ∈ c, ∀ y ∈ t, y ∉ c → ¬ Relation.ReflTransGen
        (fun u v => ∃ b ∉ hit, u ∈ bags b ∧ v ∈ bags b) x y)
    (mass : ℝ) (cap : ∀ f ⊆ pool,
      (∀ i ∈ f, ∀ j ∈ f, i ≠ j → Disjoint (path i) (path j)) →
      (f.card : ℝ) ≤ 2*mass) : (cost bags s : ℝ) ≤ 2*mass := by
  sorry

theorem two_sides {K : Type} [DecidableEq K] (s : Finset K) (x y : K)
    [Decidable (cuts s x y)] (w : ℝ) :
    (if x ∈ s ∧ y ∉ s then w else 0) + (if y ∈ s ∧ x ∉ s then w else 0) =
    if cuts s x y then w else 0 := by
  sorry

end ExcessFlowChallenge
