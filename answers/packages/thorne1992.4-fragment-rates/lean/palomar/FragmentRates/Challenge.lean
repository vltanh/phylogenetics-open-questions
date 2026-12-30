module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace FragmentRates
open Polynomial Finset

abbrev Poly := Polynomial ℝ
abbrev Table := Polynomial Poly

structure Block where
  last : ℕ
  val : ℕ → ℝ
  live : ∀ i ≤ last, val i ≠ 0
  stop : ∀ i, last < i → val i = 0

def liftW (p : Poly) : Table := p.map (C : ℝ →+* Poly)

def slice (z : ℝ) (p : Table) : Poly := p.map (evalRingHom z)

def letters (b : Block) : Table :=
  ∑ j ∈ range (b.last+1), C (C (b.val j) * X^(b.last-j)) * X^j

def lengths (A : ℕ → Poly) : List Block → Poly
  | [] => 1
  | b :: l => A b.last * lengths A l

def marks (B : Poly) (A : ℕ → Poly) : List Block → Table
  | [] => 0
  | b :: l => C B * liftW (A b.last) * marks B A l +
      C (lengths A l) * liftW B ^ l.length * letters b

def theta (r k : ℝ) := r + k*(1-r)

def denom (r k : ℝ) : Poly := 1 - C (theta r k) * X

def immortal (r k : ℝ) : Poly := C (1-k) * (1-C r*X)

def kernel (r k a s : ℝ) (d : ℕ) : Poly :=
  C a * denom r k + C ((1-s-a)*(1-r)*(1-k)) * X +
    C s * X^(d+1) * immortal r k

def contrast (p t g : ℝ) (purine : Bool) :=
  (if purine then 1-p else -p) * Real.exp (-g*t)

def normalizedLength (B : Poly) (A : ℕ → Poly) (z : ℝ) : List Block → ℝ
  | [] => 1
  | b :: l => (A b.last).eval z / B.eval z * normalizedLength B A z l

def normalizedMark (B : Poly) (A : ℕ → Poly) (z w : ℝ) : List Block → ℝ
  | [] => 0
  | b :: l => (A b.last).eval w / B.eval w * normalizedMark B A z w l +
      normalizedLength B A z l * (slice z (letters b)).eval w

def secant (x y : ℝ) := (Real.log (1-x) - Real.log (1-y))/(y-x)

def survives (k a : ℝ) := Real.exp (-(a * secant k a))

def leading (r k a : ℝ) (m : ℕ) := ((1-k)*r)^(m+1) * survives k a ^ m

def linear (u : ℝ) : Poly := 1 - C u * X

end FragmentRates

namespace FragmentRatesChallenge
open FragmentRates Polynomial Finset

theorem letter_at (b : Block) (z : ℝ) (i : ℕ) :
    (slice z (letters b)).coeff i = b.val i * z^(b.last-i) := by
  sorry

theorem mark_eq (B : Poly) (A : ℕ → Poly) (z : ℝ) (hz : B.eval z = 0)
    (b : Block) (l : List Block) :
    slice z (marks B A (b::l)) =
      C ((lengths A l).eval z) * B^l.length * slice z (letters b) := by
  sorry

theorem identify (B : Poly) (A : ℕ → Poly) (z : ℝ)
    (nz : z ≠ 0) (hz : B.eval z = 0) (nb : B ≠ 0)
    (na : ∀ j, (A j).eval z ≠ 0)
    (l k : List Block) (n : l.length = k.length)
    (lp : lengths A l = lengths A k) (mq : marks B A l = marks B A k) : l = k := by
  sorry

theorem one_link (r k a s z : ℝ) (d : ℕ) (nr : 1-r*z ≠ 0)
    (ng : 1-k*((1-r)*z/(1-r*z)) ≠ 0) :
    (denom r k).eval z *
      (a + ((1-s-a)*((1-r)*z/(1-r*z))+s*z^(d+1)) *
        ((1-k)/(1-k*((1-r)*z/(1-r*z))))) = (kernel r k a s d).eval z := by
  sorry

theorem pole (r k : ℝ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k) :
    0 < (theta r k)⁻¹ ∧ (denom r k).eval (theta r k)⁻¹ = 0 ∧
      0 < 1-r*(theta r k)⁻¹ := by
  sorry

theorem positive (r k a s : ℝ) (d : ℕ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k)
    (tk : k < 1) (hs : 0 < s) (ha : 0 ≤ 1-s-a) :
    0 < (kernel r k a s d).eval (theta r k)⁻¹ := by
  sorry

theorem ancestral (r k a s : ℝ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k)
    (tk : k < 1) (hs : 0 < s) (ha : 0 ≤ 1-s-a) (pa : 0 < a) (l u : List Block)
    (empty : (1-k)*a^l.length = (1-k)*a^u.length)
    (len : lengths (kernel r k a s) l = lengths (kernel r k a s) u)
    (mark : marks (denom r k) (kernel r k a s) l =
      marks (denom r k) (kernel r k a s) u) : l = u := by
  sorry

theorem rate_base (p t g h : ℝ) (x y : Bool) (l : 0 < p) (u : p < 1) (ht : 0 < t)
    (e : contrast p t g x = contrast p t h y) : x = y ∧ g = h := by
  sorry

theorem class_sum (n : ℕ) (mass : Fin n → Bool → ℝ)
    (allow : Fin n → Bool → Bool) :
    (∏ i, ∑ c, if allow i c then mass i c else 0) =
      ∑ x : Fin n → Bool, ∏ i, if allow i (x i) then mass i (x i) else 0 := by
  sorry

theorem covering (n : ℕ) (mass : Fin n → Bool → ℝ)
    (focus : Fin n) (chosen : Bool) :
    (∏ i, ∑ c, if i = focus → c = chosen then mass i c else 0) =
      ∑ x : Fin n → Bool, if x focus = chosen then ∏ i, mass i (x i) else 0 := by
  sorry

theorem posterior (n : ℕ) (prior : Fin n → ℝ)
    (w : Fin n → Bool → ℝ) (pos : 0 < ∑ i, prior i * ∑ c, w i c) :
    ∑ c, (∑ i, prior i * w i c) / (∑ i, prior i * ∑ j, w i j) = 1 := by
  sorry

theorem terminal (event p guess risk : ℝ) (he : 0 < event) (hp : 0 < p) (hq : p < 1)
    (lo : 0 ≤ guess) (hi : guess ≤ 1)
    (loss : event*(p*(1-guess)+(1-p)*guess) ≤ risk) :
    0 < event*min p (1-p) ∧ event*min p (1-p) ≤ risk := by
  sorry

theorem reference (b s u v t : ℝ) (hs : 0 < s) (hu : u < v) (ht : 0 < t) :
    b + s*(1/4+3/4*Real.exp (-4*v*t/3)) < b + s*(1/4+3/4*Real.exp (-4*u*t/3)) := by
  sorry

theorem concentration (n : ℕ) (cov dep : Fin n → Fin n → ℝ)
    (C V q : ℝ) (hn : 0 < n) (hc : 0 ≤ C)
    (diag : ∀ i, cov i i ≤ V) (bound : ∀ i j, i ≠ j → cov i j ≤ C * dep i j)
    (total : ∑ i, ∑ j ∈ univ.erase i, dep i j ≤ (n:ℝ)^2*q) :
    (∑ i, ∑ j, cov i j) / (n:ℝ)^2 ≤ V/n + C*q := by
  sorry

theorem eval_length (B : Poly) (A : ℕ → Poly) (z : ℝ) (hz : B.eval z ≠ 0)
    (l : List Block) :
    (lengths A l).eval z = (B.eval z)^l.length * normalizedLength B A z l := by
  sorry

theorem eval_mark (B : Poly) (A : ℕ → Poly) (z w : ℝ) (hz : B.eval z ≠ 0)
    (hw : B.eval w ≠ 0) (l : List Block) :
    B.eval z * B.eval w * (slice z (marks B A l)).eval w =
      (B.eval z * B.eval w)^l.length * normalizedMark B A z w l := by
  sorry

theorem observed (r k a s : ℝ) (hr : 0 ≤ r) (tr : r < 1) (hk : 0 < k)
    (tk : k < 1) (hs : 0 < s) (ha : 0 ≤ 1-s-a) (pa : 0 < a) (l u : List Block)
    (S : Set ℝ) (inf : S.Infinite) (reg : ∀ z ∈ S, (denom r k).eval z ≠ 0)
    (empty : (1-k)*a^l.length = (1-k)*a^u.length)
    (len : ∀ z ∈ S, normalizedLength (denom r k) (kernel r k a s) z l =
      normalizedLength (denom r k) (kernel r k a s) z u)
    (mark : ∀ z ∈ S, ∀ w ∈ S, normalizedMark (denom r k) (kernel r k a s) z w l =
      normalizedMark (denom r k) (kernel r k a s) z w u) : l = u := by
  sorry

theorem log_bounds (x y : ℝ) (xy : x < y) (yl : y < 1) :
    1/(1-x) ≤ secant x y ∧ secant x y ≤ 1/(1-y) := by
  sorry

theorem death_order (k a j b : ℝ) (hk : 0 < k) (ka : k < a) (jb : j < b)
    (bl : b < 1) (kj : k < j) (ab : a < b) :
    survives j b ≤ survives k a := by
  sorry

theorem leading_order (r k a t j b : ℝ) (m : ℕ)
    (hr : 0 ≤ r) (rt : r < t) (ht : t < 1)
    (hk : 0 < k) (ka : k < a) (al : a < 1) (hj : 0 < j) (jb : j < b) (bl : b < 1)
    (pole_eq : theta r k = theta t j) (empty : (1-k)*a^m = (1-j)*b^m) :
    leading r k a m < leading t j b m := by
  sorry

theorem unique_pole (x y : ℝ) (i j : ℕ) (P Q : Poly) (hx : 0 < x) (hi : 0 < i)
    (p : P.eval x⁻¹ ≠ 0) (q : Q.eval y⁻¹ ≠ 0)
    (h : P * linear y^j = Q * linear x^i) : x = y ∧ i = j ∧ P = Q := by
  sorry

theorem background (x p : ℝ) (e : ℕ) (P T R : Poly) (hx : 0 < x) (he : 0 < e)
    (hp : P.eval x⁻¹ ≠ 0)
    (h : T = C (p * e * x) * P + linear x * R) :
    T.eval x⁻¹ / (e * x * P.eval x⁻¹) = p := by
  sorry

theorem link_top (r k a s : ℝ) (d : ℕ) (hr : 0 < r) (hk : k < 1) (hs : 0 < s) :
    (kernel r k a s d).natDegree = d+2 ∧
      (kernel r k a s d).leadingCoeff = s*(-((1-k)*r)) := by
  sorry

theorem numerator (r k a : ℝ) (l : List Block) (hr : 0 < r) (hk : k < 1) :
    (immortal r k * lengths (kernel r k a (survives k a)) l).natDegree =
      1 + (l.map (fun b => b.last+2)).sum ∧
    |(immortal r k * lengths (kernel r k a (survives k a)) l).leadingCoeff| =
      leading r k a l.length := by
  sorry

theorem singletons (k a s : ℝ) (l : List Block) (unit : ∀ b ∈ l, b.last = 0) :
    (immortal 0 k * lengths (kernel 0 k a s) l).natDegree ≤ l.length := by
  sorry

theorem parameters (r k a t j b : ℝ) (m : ℕ) (hm : 0 < m)
    (hr : 0 ≤ r) (rl : r < 1) (ht : 0 ≤ t) (tl : t < 1)
    (hk : 0 < k) (ka : k < a) (al : a < 1) (hj : 0 < j) (jb : j < b) (bl : b < 1)
    (pole_eq : theta r k = theta t j) (empty : (1-k)*a^m = (1-j)*b^m)
    (eq : leading r k a m = leading t j b m) : r = t ∧ k = j ∧ a = b := by
  sorry

theorem centered (p x : ℝ) :
    (p+x)*(1-p)^2 + (1-(p+x))*(-p)^2 = p*(1-p)+(1-2*p)*x := by
  sorry

theorem inserted (n : ℕ) (cross : Fin n → Fin n → ℝ) (p : ℝ) (speed : Fin n → ℝ)
    (diag : ∀ i, cross i i = p*(1-p)*speed i^2)
    (off : ∀ i j, i ≠ j → cross i j = 0) :
    (∑ i, ∑ j, cross i j) = p*(1-p)*∑ i, speed i^2 := by
  sorry

theorem cherry (mass p q x y s root joint : ℝ) (hm : 0 < mass)
    (hp : 0 < p) (hl : p < 1) (hs : 0 < s)
    (e : joint = s^2*(root+mass*(p*(1-p))*(q*x+(1-q)*y))) :
    (joint/s^2-root)/(mass*p*(1-p)) = q*x+(1-q)*y := by
  sorry

theorem variance (x y q : ℝ) :
    q*x^2+(1-q)*y^2 - (q*x+(1-q)*y)^2 = q*(1-q)*(x-y)^2 := by
  sorry

theorem detect (x y q : ℝ) (hq : 0 < q) (hl : q < 1) :
    0 < q*x^2+(1-q)*y^2 - (q*x+(1-q)*y)^2 ↔ x ≠ y := by
  sorry

theorem mixture (x y q a b c : ℝ) (ha : a = q*x+(1-q)*y)
    (hb : b = q*x^2+(1-q)*y^2) (hc : c = q*x^3+(1-q)*y^3)
    (hv : 0 < b-a^2) :
    (c-a*b)/(b-a^2) = x+y ∧ (x+y)*a-b = x*y ∧ (a-y)/(x-y) = q := by
  sorry

theorem double_time (c t first second : ℝ) (hc : 0 < c) (ht : 0 < t) (hl : t < 1)
    (h : first = c/(1-t)) (f : second = c/(1-t^2)) :
    first/second-1 = t ∧ first*(1-t) = c := by
  sorry

end FragmentRatesChallenge
