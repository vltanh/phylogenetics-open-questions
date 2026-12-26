module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace Alloc
open Finset

abbrev Strand := ℕ → ℕ
abbrev Routes (K : Type) := K → Strand
abbrev Price := ℕ → ℕ → ℕ → ℝ → ℝ

def sites {K : Type} [Fintype K] (x : Routes K) (s : ℕ) :=
  univ.image (fun i => x i s)

def arcs {K : Type} [Fintype K] (x : Routes K) (s : ℕ) :=
  univ.image (fun i => (x i s, x i (s+1)))

def Separate {K : Type} (x : Routes K) (a b : ℕ) : Prop :=
  ∀ s, a ≤ s → s ≤ b → Function.Injective (fun i => x i s)

def Diff (x y : Strand) (a b : ℕ) : Prop :=
  ∃ s, a ≤ s ∧ s ≤ b ∧ x s ≠ y s

def Changes {K : Type} [Fintype K] (x y : Routes K) (a b : ℕ) : Prop :=
  ∃ s, a ≤ s ∧ s < b ∧ arcs x s ≠ arcs y s

def cost (w : Price) (x : Strand) (a b : ℕ) (t : ℝ) :=
  ∑ s ∈ Ico a b, w s (x s) (x (s+1)) t

def total {K : Type} [Fintype K] (w : Price) (x : Routes K) (a b : ℕ) (t : ℝ) :=
  ∑ i, cost w (x i) a b t

def Short (w : Price) (t : ℝ) (n : ℕ) (x : Strand) : Prop :=
  ∀ (a b : ℕ) (y : Strand), a ≤ b → b ≤ n → x a = y a → x b = y b →
    Diff x y a b → cost w x a b t < cost w y a b t

def Strong {K : Type} [Fintype K] (w : Price) (t : ℝ) (n : ℕ) (x : Routes K) : Prop :=
  Separate x 0 n ∧ (∀ i, Short w t n (x i)) ∧
    ∀ (a b : ℕ) (y : Routes K), a ≤ b → b ≤ n →
    sites x a = sites y a → sites x b = sites y b →
    Changes x y a b → total w x a b t < total w y a b t

def Test (u v : ℝ) (f g : ℝ → ℝ) : Prop :=
  f u < g u → f v ≤ g v

structure Cuts (n r : ℕ) where
  d : ℕ → ℕ
  e : ℕ → ℕ
  start : d 0 = 0
  finish : d (r+1) = n
  sorted : ∀ a b, a ≤ b → b ≤ r+1 → d a ≤ d b
  inside : ∀ j, 0 < j → j ≤ r → d j ≤ e j ∧ e j ≤ d (j+1)

def Meets {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K)
    (a : ℕ) (i j : K) (s : ℕ) : Prop :=
  c.d a ≤ s ∧ s ≤ c.e a ∧ x i s = y j s

def Full {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K) : Prop :=
  ∀ a, 0 < a → a ≤ r → ∀ j, ∃ i s, Meets c x y a i j s

def Contacts {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K)
    (pt : ℕ → K → K → ℕ) : Prop :=
  ∀ a i j, (∃ s, Meets c x y a i j s) → Meets c x y a i j (pt a i j)

def Checks {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ) : Prop :=
  (∀ a b, 0 < a → a < b → b ≤ r → b ≤ a+h → ∀ i j,
    Meets c x y a i j (pt a i j) → Meets c x y b i j (pt b i j) →
    Test u v (cost w (x i) (pt a i j) (pt b i j))
      (cost w (y j) (pt a i j) (pt b i j))) ∧
  (∀ a b, a < b → b ≤ r+1 → b ≤ a+h →
    Test u v (total w x (c.d a) (c.d b)) (total w y (c.d a) (c.d b)))

def ConvexOnSteps (p : ℕ → Prop) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → p a → p c → p b

def flips (p : ℕ → Prop) (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter (fun i => ¬(p i ↔ p (i+1)))

def hits {K L : Type} (x : Routes K) (y : Routes L) (ij : K × L) (s : ℕ) :=
  x ij.1 s = y ij.2 s

def events {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L) (n : ℕ) :=
  univ.biUnion (fun ij => flips (hits x y ij) n)

end Alloc

namespace AllocChallenge
open Alloc Finset

theorem no_return (w : Price) (u v : ℝ) (n a b s : ℕ) (x y : Strand)
    (hx : Short w u n x) (hy : Short w v n y) (ha : a ≤ s) (hb : s ≤ b) (bn : b ≤ n)
    (left : x a = y a) (right : x b = y b)
    (test : Test u v (cost w x a b) (cost w y a b)) : x s = y s := by
  sorry

theorem miss {K : Type} [Fintype K] (x y : Routes K) (s : ℕ)
    (sx : Function.Injective (fun i => x i s)) (sy : Function.Injective (fun i => y i s))
    (diff : sites x s ≠ sites y s) : ∃ j, ∀ i, x i s ≠ y j s := by
  sorry

theorem fresh {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (test : Checks w u v c x y pt h) (a b : ℕ) (pa : 0 < a) (ab : a < b)
    (br : b ≤ r) (near : b ≤ a + h) (i j : K)
    (aa : Meets c x y a i j (pt a i j)) (bb : Meets c x y b i j (pt b i j)) :
    x i (c.d b) = y j (c.d b) := by
  sorry

theorem common {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (full : Full c x y) (chosen : Contacts c x y pt) (test : Checks w u v c x y pt h)
    (cap : Fintype.card K * Fintype.card K < h)
    (a : ℕ) (enough : a+h ≤ r) :
    ∃ b, a < b ∧ b ≤ a+h ∧ sites x (c.d b) = sites y (c.d b) := by
  sorry

theorem agreement {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (full : Full c x y) (chosen : Contacts c x y pt) (test : Checks w u v c x y pt h)
    (cap : Fintype.card K * Fintype.card K < h)
    (left : sites x 0 = sites y 0) (right : sites x n = sites y n) :
    ∀ s, s < n → arcs x s = arcs y s := by
  sorry

theorem spare {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L)
    (a b : ℕ) (ab : a ≤ b) (sep : Separate y a b)
    (size : Fintype.card K < Fintype.card L)
    (steady : ∀ i j s, a ≤ s → s ≤ b → x i s = y j s → x i a = y j a) :
    ∃ j, ∀ i s, a ≤ s → s ≤ b → x i s ≠ y j s := by
  sorry

theorem augment {K : Type} (x : Routes K) (z : Strand) (a b : ℕ)
    (sep : Separate x a b) (free : ∀ i s, a ≤ s → s ≤ b → x i s ≠ z s) :
    Separate (fun i : Option K => i.elim z x) a b := by
  sorry

theorem flip_mem (p : ℕ → Prop) (n i : ℕ) :
    i ∈ flips p n ↔ i < n ∧ ¬(p i ↔ p (i+1)) := by
  sorry

theorem variation (p : ℕ → Prop) (n : ℕ) (conv : ConvexOnSteps p) :
    (flips p n).card ≤ 2 := by
  sorry

theorem meetings {K L : Type} [Fintype K] [Fintype L] (w : Price) (u : ℝ)
    (x : Routes K) (y : Routes L) (n : ℕ)
    (sx : ∀ i, Short w u n (x i)) (sy : ∀ j, Short w u n (y j)) :
    (events x y n).card ≤ Fintype.card K * Fintype.card L * 2 := by
  sorry

theorem calm {K L : Type} [Fintype K] [Fintype L] (x : Routes K) (y : Routes L)
    (a b n : ℕ) (ab : a ≤ b) (bn : b ≤ n) (sep : Separate y a b)
    (size : Fintype.card K < Fintype.card L)
    (quiet : ∀ t, a ≤ t → t < b → t ∉ events x y n) :
    ∃ j, ∀ i s, a ≤ s → s ≤ b → x i s ≠ y j s := by
  sorry

theorem line_interval (a b : ℝ) (t : ℕ → ℝ) (inc : Monotone t) :
    ConvexOnSteps (fun i => a * t i + b < 0) := by
  sorry

theorem exchange {K : Type} [Fintype K] [DecidableEq K] (q : ℕ)
    (gap : ℕ → ℕ → Equiv.Perm K → ℝ)
    (fixed : ∀ i j, i < j → j ≤ q → gap i j (Equiv.refl K) = 0)
    (splice : ∀ i j l, i < j → j < l → l ≤ q → ∀ f g : Equiv.Perm K,
      gap i l (f.trans g) ≤ gap i j f + gap j l g)
    (bad : ∀ i, i < q → ∃ f, gap i (i+1) f < 0) :
    q < Nat.factorial (Fintype.card K) := by
  sorry

theorem concentrate (weight : ℕ → ℕ → ℕ) (n a b j : ℕ) (ab : a ≤ b) (bn : b ≤ n)
    (add : ∀ u v z, u ≤ v → v ≤ z → z ≤ n → weight u v + weight v z ≤ weight u z)
    (cap : weight 0 n ≤ j) (full : j ≤ weight a b) : weight 0 a = 0 ∧ weight b n = 0 := by
  sorry

theorem charged {I J : Type} [DecidableEq J] (s : Finset I) (pay : I → Finset J)
    (cover : Finset J) (m : ℕ) (sub : ∀ i ∈ s, pay i ⊆ cover)
    (freq : ∀ j ∈ cover, (s.filter (fun i => j ∈ pay i)).card ≤ m) :
    ∑ i ∈ s, (pay i).card ≤ cover.card * m := by
  sorry

theorem count {K T E C : Type} [Fintype K] [DecidableEq E] [DecidableEq C]
    (w : Price) (n : ℕ) (s : Finset T) (ends : Finset E) (cells : Finset C)
    (key : T → E) (part : T → C) (x : T → Routes K) (time : T → ℝ)
    (keys : ∀ i ∈ s, key i ∈ ends) (cover : ∀ i ∈ s, part i ∈ cells)
    (boundaries : ∀ i ∈ s, ∀ j ∈ s, key i = key j →
      sites (x i) 0 = sites (x j) 0 ∧ sites (x i) n = sites (x j) n)
    (opt : ∀ i ∈ s, Strong w (time i) n (x i))
    (unique : ∀ i ∈ s, ∀ j ∈ s, key i = key j →
      (∀ z, z < n → arcs (x i) z = arcs (x j) z) → i = j)
    (tests : ∀ i ∈ s, ∀ j ∈ s, part i = part j → ∃ r, ∃ c : Cuts n r, ∃ pt,
      Full c (x i) (x j) ∧ Contacts c (x i) (x j) pt ∧
      Checks w (time i) (time j) c (x i) (x j) pt
        (Fintype.card K * Fintype.card K + 1)) :
    s.card ≤ ends.card * cells.card := by
  sorry

theorem window_cost {I J : Type} [DecidableEq J] (s : Finset I) (pay : I → Finset J)
    (cover : Finset J) (extra : I → ℕ) (base b h d r same total : ℕ)
    (sub : ∀ i ∈ s, pay i ⊆ cover)
    (freq : ∀ j ∈ cover, (s.filter (fun i => j ∈ pay i)).card ≤ h)
    (occ : cover.card ≤ 2 * b * same)
    (windows : s.card ≤ base * b) (localBound : ∀ i ∈ s, extra i ≤ r * ((pay i).card + 1))
    (refine : total ≤ d * (base + ∑ i ∈ s, extra i)) :
    total ≤ (2*d*r*h)*b*same + d * (1+r*b)*base := by
  sorry

theorem overlay {T : Type} [DecidableEq T] (pool : Finset T) (live : T → ℕ → Prop)
    (n : ℕ) (steady : ∀ i ∈ pool, ConvexOnSteps (live i)) :
    (pool.biUnion (fun i => flips (live i) n)).card ≤ pool.card * 2 := by
  sorry

theorem active {T : Type} [DecidableEq T] (pool : Finset T) (live : T → ℕ → Prop)
    (n a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) (i : T) (hi : i ∈ pool)
    (same : ∀ s, a ≤ s → s < b → s ∉ pool.biUnion (fun j => flips (live j) n)) :
    live i a ↔ live i b := by
  sorry

theorem envelope (A b L M : ℕ) (F : ℕ → ℕ → ℕ) (positive : 0 < M)
    (base : ∀ d, F 0 d = 1) (initial : ∀ i, F i 0 ≤ M)
    (step : ∀ i d, F (i+1) (d+1) ≤ A*b*F (i+1) d + L*F i d)
    (i d : ℕ) : F i d ≤ M * (L+1)^i * (A*b+1)^d := by
  sorry

theorem exponent (A b a d : ℕ) (large : (A+1)^a ≤ b) (pos : 0 < b) :
    ((A*b+1)^d)^a ≤ (b^d)^(a+1) := by
  sorry

theorem near_linear (A b L M a : ℕ) (F : ℕ → ℕ → ℕ)
    (positive : 0 < M) (large : (A+1)^a ≤ b) (pos : 0 < b)
    (base : ∀ d, F 0 d = 1) (initial : ∀ i, F i 0 ≤ M)
    (step : ∀ i d, F (i+1) (d+1) ≤ A*b*F (i+1) d + L*F i d)
    (i d n : ℕ) (pad : b^d ≤ b*n) :
    (F i d)^a ≤ (M*(L+1)^i)^a * b^(a+1) * n^(a+1) := by
  sorry

theorem accumulate (larger smaller next rest A b L H : ℕ)
    (old : rest ≤ H * smaller)
    (row : next ≤ A*b*larger + L*smaller) :
    next + rest ≤ A*b*(larger+smaller) + (L+H)*smaller := by
  sorry

theorem overlap {V P : Type} (bags : ℕ → Finset V) (x : ℕ → V → P)
    (interval : ∀ z, ConvexOnSteps (fun i => z ∈ bags i))
    (agree : ∀ i z, z ∈ bags i → z ∈ bags (i+1) → x i z = x (i+1) z)
    (a b : ℕ) (z : V) (ha : z ∈ bags a) (hb : z ∈ bags b) :
    x a z = x b z := by
  sorry

theorem allocation {V P I : Type} [Fintype I] (bags : ℕ → Finset V) (x : ℕ → V → P)
    (interval : ∀ z, ConvexOnSteps (fun i => z ∈ bags i))
    (agree : ∀ i z, z ∈ bags i → z ∈ bags (i+1) → x i z = x (i+1) z)
    (rep : V → ℕ) (cover : ∀ z, z ∈ bags (rep z))
    (l r : I → V) (owner : I → ℕ) (hl : ∀ i, l i ∈ bags (owner i))
    (hr : ∀ i, r i ∈ bags (owner i)) (price : I → P → P → ℝ → ℝ) (t : ℝ) :
    ∑ i, price i (x (owner i) (l i)) (x (owner i) (r i)) t =
      ∑ i, price i (x (rep (l i)) (l i)) (x (rep (r i)) (r i)) t := by
  sorry

theorem lattice {I T : Type} [Fintype I] (s : Finset T)
    (r : I → ℕ) (a : T → I → ℕ) (height : T → ℝ) (sample : T → ℝ)
    (h base : ℝ) (scope : ∀ x ∈ s, ∀ i, a x i ≤ r i)
    (win : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (base + h * (∑ i, a x i : ℕ)) * sample x + height x <
      (base + h * (∑ i, a y i : ℕ)) * sample x + height y) :
    s.card ≤ (∑ i, r i) + 1 := by
  sorry

theorem penalty {T : Type} (real : T → Prop) (costs : T → ℝ) (limit : ℝ)
    (ban : ∀ x, ¬real x → limit ≤ costs x)
    (a : T) (cheap : costs a < limit) (x : T) (win : ∀ y, costs x ≤ costs y) :
    real x := by
  sorry

theorem scarce {K : Type} {n r : ℕ} (c : Cuts n r) (x y : Routes K)
    (sx : Separate x 0 n)
    (available : ∀ a, 0 < a → a ≤ r → ∃ good : Strand → Prop,
      (∀ i, good (x i)) ∧ (∀ j, good (y j)) ∧
      ¬∃ z : Routes (Option K), Separate z (c.d a) (c.e a) ∧ ∀ i, good (z i)) :
    Full c x y := by
  sorry

theorem frequency (s : Finset ℕ) (j h : ℕ) :
    (s.filter (fun i => i ≤ j ∧ j ≤ i+h)).card ≤ h+1 := by
  sorry

theorem join_count {T U V : Type} [DecidableEq U] [DecidableEq V] (s : Finset T)
    (windows : Finset U) (hints : Finset V) (block : T → U) (hint : T → V)
    (ok : ∀ t ∈ s, block t ∈ windows ∧ hint t ∈ hints)
    (inj : ∀ i ∈ s, ∀ j ∈ s, block i = block j → hint i = hint j → i = j) :
    s.card ≤ windows.card * hints.card := by
  sorry

theorem split_cost (b d e z w p q : ℕ)
    (plain : p ≤ e*(b*(2*z)+1)) (focus : q ≤ b*(d*(2*(w+2*z)+1))) :
    p+q ≤ 2*d*b*w + (e*(2*b+1)+5*d*b)*(z+1) := by
  sorry

theorem local_row (b h d r G f base same total : ℕ)
    (first : base ≤ G*f)
    (bound : total ≤ (2*d*r*h)*b*same + d * (1+r*b)*base) :
    total ≤ (2*d*r*h)*b*same + (d*(1+r*b)*G)*f := by
  sorry

end AllocChallenge
