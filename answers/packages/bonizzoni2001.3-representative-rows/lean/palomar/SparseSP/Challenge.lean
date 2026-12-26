module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace SparseSP
open Finset

def Rep {A : Type} (x : ℕ → A) (a b p : ℕ) : Prop :=
  ∀ i, a ≤ i → i + p < b → x i = x (i+p)

def Least {A : Type} (x : ℕ → A) (a b p : ℕ) : Prop :=
  0 < p ∧ Rep x a b p ∧ ∀ q, 0 < q → Rep x a b q → p ≤ q

def Marker {A : Type} (x : ℕ → A) (a b r : ℕ) : Prop :=
  ∀ p, 0 < p → p ≤ r → ¬Rep x a b p

def Periodic {A : Type} (x : List A) (p : ℕ) : Prop :=
  ∀ i (hi : i < x.length) (hp : i + p < x.length), x[i] = x[i+p]

def Sparse {I : Type} (rare : I → Finset ℕ) (slots : Finset ℕ) : Prop :=
  ∀ i z, z ∈ rare i → z ∈ slots

def tip {A : Type} (d : A → A → ℝ) (e : A) (a b : A) : ℝ :=
  d e a + d e b - d a b

def Weight {A : Type} [Fintype A] (p : A → ℝ) := ∑ a, p a

def Bill {A : Type} [Fintype A] (d : A → A → ℝ) (x y : A → ℝ) :=
  ∑ a, ∑ b, d a b * x a * y b

def Rad {A : Type} [Fintype A] (d : A → A → ℝ) (e : A) (x : A → ℝ) :=
  ∑ a, d e a * x a

def Reward {A : Type} [Fintype A] (d : A → A → ℝ) (e : A) (x : A → ℝ) :=
  Bill (tip d e) x x

def dev {A : Type} [DecidableEq A] (e : A) (x : A → ℝ) (a : A) :=
  if e = a then (0 : ℝ) else x a

def Matrix {A : Type} (d : A → A → ℝ) (m : ℝ) : Prop :=
  (∀ a, d a a = 0) ∧ (∀ a b, d a b = d b a) ∧
  (∀ a b c, d a c ≤ d a b + d b c) ∧ (∀ a b, d a b ≤ m) ∧
  (∀ a b, a ≠ b → 1 ≤ d a b)

end SparseSP

namespace SparseSPChallenge
open SparseSP Finset

theorem reset {A : Type} (x : ℕ → A) (a b r u v : ℕ)
    (mark : Marker x a b r) (band : u ≤ v+r ∧ v ≤ u+r)
    (same : ∀ i j, a ≤ i → i < b → a ≤ j → j < b → i+u = j+v → x i = x j) :
    u = v := by
  sorry

theorem transfer {A : Type} (x : ℕ → A) (a b p q : ℕ) (hp : 0 < p)
    (wide : a+1+p+q ≤ b) (full : Rep x a b p) (tail : Rep x (a+1) b q) :
    Rep x a b q := by
  sorry

theorem extend_end {A : Type} (x : ℕ → A) (a b p q : ℕ) (hp : 0 < p)
    (wide : a+p+q ≤ b) (full : Rep x a (b+1) p) (head : Rep x a b q) :
    Rep x a (b+1) q := by
  sorry

theorem slide {A : Type} (x : ℕ → A) (a b p q : ℕ)
    (wide : a+1+p+q ≤ b) (left : Least x a b p) (right : Least x (a+1) (b+1) q) :
    p = q := by
  sorry

theorem run_period {A : Type} (x : ℕ → A) (a t r : ℕ) (f : ℕ → ℕ)
    (localP : ∀ j, j ≤ t → Least x (a+j) (a+j+2*r+1) (f j))
    (short : ∀ j, j ≤ t → f j ≤ r) :
    Rep x a (a+t+2*r+1) (f 0) ∧ f 0 = f t := by
  sorry

theorem pack {A : Type} (x y z : List A) (p : ℕ) (first : x.length = p)
    (last : z.length = p) (per : Periodic (x ++ y ++ z) p) :
    x ++ y ++ z = y ++ z ++ z := by
  sorry

theorem bounds {A : Type} (d : A → A → ℝ) (m : ℝ) (metric : Matrix d m)
    (a b e : A) : 0 ≤ tip d e a b ∧ tip d e a b ≤ 2*m ∧ tip d e a b ≤ 2*d e a := by
  sorry

theorem identity {A : Type} [Fintype A] (d : A → A → ℝ) (x : A → ℝ) (e : A) :
    Bill d x x + Reward d e x = 2 * Weight x * Rad d e x := by
  sorry

theorem ignore_base {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) :
    Reward d e x = Reward d e (dev e x) := by
  sorry

theorem volume {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) (non : ∀ a, 0 ≤ x a) :
    Weight (dev e x) ≤ Rad d e x := by
  sorry

theorem private_cost {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) (non : ∀ a, 0 ≤ x a) (small : ℝ)
    (rare : Weight (dev e x) ≤ small) :
    Reward d e x ≤ 2 * small * Rad d e x := by
  sorry

theorem product_gap (a b c d h : ℝ) (pos : 0 ≤ b) (non : 0 ≤ c) (ac : a ≤ c+h)
    (bd : b ≤ d+h) : a*b - c*d ≤ h*(b+c) := by
  sorry

theorem sum_pair {A : Type} [Fintype A] (x y : A → ℝ) (t : ℝ) :
    ∑ a, ∑ b, t*(x b+y a) =
      t * Fintype.card A * (Weight x + Weight y) := by
  sorry

theorem lose {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m h : ℝ) (metric : Matrix d m) (hm : 0 ≤ m) (hh : 0 ≤ h) (e : A)
    (x y : A → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (cover : ∀ a, a ≠ e → x a ≤ y a + h) :
    Reward d e x - Reward d e y ≤
      2*m*h*Fintype.card A*(Rad d e x + Rad d e y) := by
  sorry

theorem mixture {A I : Type} [Fintype A] [Fintype I]
    (d : A → A → ℝ) (row : I → A → ℝ) :
    Bill d (fun a => ∑ i, row i a) (fun a => ∑ i, row i a) =
    ∑ i, ∑ j, Bill d (row i) (row j) := by
  sorry

theorem remove_self {I : Type} [Fintype I] [DecidableEq I] (cost : I → I → ℝ)
    (self : ∀ i, 0 ≤ cost i i) :
    (∑ i, ∑ j ∈ univ.erase i, cost i j) ≤ ∑ i, ∑ j, cost i j := by
  sorry

theorem increment (z g : ℝ) (l : -1 ≤ g) (r : g ≤ 1) :
    (max 0 (z+g))^2 ≤ (max 0 z)^2 + 2 * (max 0 z) * g + 1 := by
  sorry

theorem potential {I : Type} [Fintype I] (z g : I → ℝ)
    (l : ∀ i, -1 ≤ g i) (r : ∀ i, g i ≤ 1)
    (oracle : ∑ i, max 0 (z i) * g i ≤ 0) :
    ∑ i, (max 0 (z i + g i))^2 ≤ ∑ i, (max 0 (z i))^2 + Fintype.card I := by
  sorry

theorem target {I : Type} [Fintype I] (z g : ℕ → I → ℝ)
    (init : ∀ i, z 0 i = 0) (step : ∀ j i, z (j+1) i = z j i + g j i)
    (l : ∀ j i, -1 ≤ g j i) (r : ∀ j i, g j i ≤ 1)
    (oracle : ∀ j, ∑ i, max 0 (z j i) * g j i ≤ 0)
    (T : ℕ) (h : ℝ) (pos : 0 ≤ h)
    (enough : (Fintype.card I : ℝ) ≤ T*h^2) (i : I) :
    z T i ≤ T*h := by
  sorry

theorem round_one {I : Type} [Fintype I] (p c : I → ℝ) (h : ℝ)
    (non : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (cap : ∑ i, p i * c i ≤ h) :
    ∃ i, 0 < p i ∧ c i ≤ h := by
  sorry

theorem shared {A : Type} (d : A → A → ℝ) (m : ℝ) (metric : Matrix d m)
    (x y z a : A) :
    d y z ≤ d x z + d a x + d a y := by
  sorry

theorem copies {I : Type} [Fintype I] [Nonempty I] (price : I → ℝ) (inner : ℝ)
    (non : 0 ≤ inner) :
    ∃ i, Fintype.card I * price i ≤ (∑ j, price j) + inner := by
  sorry

theorem block (old new a b good next before after z h : ℝ)
    (star : 0 ≤ a) (few : z ≤ 2*h)
    (choice : next + (z+h)*b ≤ good + (z+h)*a)
    (cross : after ≤ before + z*(a+b))
    (score : new-old = (next-good)+(after-before)) :
    new + h*b ≤ old + h*a + 4*h*a := by
  sorry

theorem reassemble {I : Type} [Fintype I] (a b old new : I → ℝ)
    (h s t opt val : ℝ)
    (each : ∀ i, new i + h*b i ≤ old i + h*a i + 4*h*a i)
    (rad : ∑ i, a i = s) (out : ∑ i, b i = t)
    (first : ∑ i, old i = opt) (last : ∑ i, new i = val) :
    val + h*t ≤ opt + 5*h*s := by
  sorry

theorem normalize (k opt s t val h : ℝ) (pos : 0 < h) (least : opt ≤ val)
    (center : k*s ≤ 2*opt)
    (join : val + (h*k)*t ≤ opt + 5*(h*k)*s) :
    val + h*(k*t) ≤ opt + 10*h*opt ∧ k*t ≤ 10*opt := by
  sorry

theorem markers {I J : Type} [DecidableEq J] [Nonempty J] (m : Finset I)
    (tiles : I → Finset J) (dirty : Finset J) (s : ℕ)
    (apart : ∀ i ∈ m, ∀ j ∈ m, ∀ a, a ∈ tiles i → a ∈ tiles j → i = j)
    (budget : dirty.card ≤ s) (many : s < m.card) :
    ∃ i ∈ m, ∀ a ∈ tiles i, a ∉ dirty := by
  sorry

theorem locations {I : Type} [Fintype I] (rare : I → Finset ℕ) (s : ℕ)
    (bound : ∀ i, (rare i).card ≤ s) :
    ∃ slots, Sparse rare slots ∧ slots.card ≤ Fintype.card I * s := by
  sorry

theorem drop {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (d : A → A → ℝ) (m v : ℝ) (metric : Matrix d m)
    (x : C → A → ℝ) (gap : A) (non : ∀ i a, 0 ≤ x i a)
    (rare : ∀ i, Weight (dev gap (x i)) ≤ v) :
    ∑ i, Reward d gap (x i) ≤ 2*v*∑ i, Rad d gap (x i) := by
  sorry

theorem compare {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (d : A → A → ℝ) (m h k : ℝ) (metric : Matrix d m)
    (hm : 0 ≤ m) (hh : 0 ≤ h) (hk : 0 ≤ k) (e : C → A)
    (x y : C → A → ℝ) (nx : ∀ i a, 0 ≤ x i a) (ny : ∀ i a, 0 ≤ y i a)
    (matchUp : ∀ i a, a ≠ e i → x i a ≤ y i a + 2*h*k) :
    (∑ i, Reward d (e i) (x i)) - (∑ i, Reward d (e i) (y i)) ≤
      2*m*(2*h*k)*Fintype.card A*((∑ i, Rad d (e i) (x i)) + ∑ i, Rad d (e i) (y i)) := by
  sorry

theorem scheme (opt val answer s t k h m q kept trial lost : ℝ)
    (hk : 0 ≤ k) (hh : 0 < h) (hm : 0 ≤ m) (hq : 0 ≤ q)
    (best : opt ≤ val) (near : val + h*(k*s) ≤ opt + 10*h*opt)
    (bill : 2*val = 2*k*s - kept - lost)
    (privateBound : lost ≤ 2*(h*k)*s)
    (goal : kept - trial ≤ 2*m*(2*h*k)*q*(s+t))
    (budget : t ≤ s)
    (rounding : 2*answer ≤ 2*k*t - trial) :
    answer ≤ (1+(10+40*m*q)*h)*opt := by
  sorry

theorem quantize (v a b h k : ℝ) (bin : v ≤ a + h*k) (close : a ≤ b + h*k) :
    v ≤ b + 2*h*k := by
  sorry

theorem entries {I : Type} [Fintype I] (x : I → ℝ) (units : I → ℕ) (h k s : ℝ)
    (fit : ∀ i, (units i:ℝ)*(h*k) ≤ x i) (total : ∑ i, x i ≤ s) :
    ((∑ i, units i : ℕ) : ℝ)*(h*k) ≤ s := by
  sorry

theorem row_cover (opt w k e score out eps : ℝ)
    (one : score ≤ opt+(k-1)*e) (two : out ≤ score+(k-1)*e)
    (pair : w ≤ opt) (non : 0 ≤ eps) (cert : 2*(k-1)*e ≤ eps*w) :
    out ≤ (1+eps)*opt := by
  sorry

theorem star (w k opt s : ℝ) (hk : 0 < k)
    (upper : k*opt ≤ 2*(k-1)*w) (lower : 0 ≤ w)
    (best : k*s ≤ 2*opt) :
    k*s ≤ 4*w := by
  sorry

theorem gap_period {A : Type} (x : ℕ → A) (a b r : ℕ)
    (long : a+2*r+1 ≤ b)
    (empty : ∀ i, a ≤ i → i+2*r+1 ≤ b → ¬ Marker x i (i+2*r+1) r) :
    ∃ p, 0 < p ∧ p ≤ r ∧ Rep x a b p := by
  sorry

theorem slice {A : Type} (x : ℕ → A) (a b p u : ℕ)
    (per : Rep x a b p) (s : List A) (lo : a ≤ u) (hi : u+s.length ≤ b)
    (readAt : ∀ i (h : i < s.length), s[i] = x (u+i)) : Periodic s p := by
  sorry

theorem band (cur ref t b : ℕ) (l : t ≤ cur+b) (u : cur ≤ t+b)
    (l' : t ≤ ref+b) (u' : ref ≤ t+b) : cur ≤ ref+2*b ∧ ref ≤ cur+2*b := by
  sorry

theorem positions (a b r t p first last left right : ℕ)
    (per : p ≤ r) (few : first+last ≤ t)
    (bounds : left = a+r+p*first ∧ right+p*last + (b-2*r-a)%p = b-r)
    (pos : 0 < p) :
    left ≤ a+r+r*t ∧ b ≤ right+2*r+r*t := by
  sorry

theorem outliers {I : Type} [Fintype I] (cost : I → ℝ) (bad : Finset I)
    (k B h : ℝ) (hk : 0 < B) (non : ∀ i, 0 ≤ cost i)
    (spend : ∀ i ∈ bad, B ≤ cost i) (total : ∑ i, cost i ≤ h*k*B) :
    (bad.card : ℝ) ≤ h*k := by
  sorry

theorem guess (w opt k s h : ℝ) (pos : 0 < k)
    (cost : k*opt ≤ 2*(k-1)*w) (dist : 0 ≤ w)
    (bound : k*s ≤ 10*opt) (total : ℕ)
    (units : (total:ℝ)*(h*k) ≤ s) :
    (total:ℝ)*h*k^2 ≤ 20*w := by
  sorry

end SparseSPChallenge
