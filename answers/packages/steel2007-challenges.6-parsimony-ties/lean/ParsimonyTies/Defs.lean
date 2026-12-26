module
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Find
public import Mathlib.Data.List.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Lattice.Nat

public import Mathlib.Algebra.BigOperators.Fin

@[expose] public noncomputable section

namespace ParsimonyTies

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin (n - 2)
abbrev Graph (n : ℕ) := Vertex n → Vertex n → Bool
abbrev Column (n r : ℕ) := Fin n → Fin r
abbrev DataSet (n r k : ℕ) := Fin k → Column n r
abbrev Parameters (n : ℕ) := Vertex n → Vertex n → ℝ
abbrev Rule (n r k : ℕ) := DataSet n r k → Graph n → ℝ

def number {n : ℕ} : Vertex n → ℕ :=
  Sum.elim Fin.val (fun i => n + i.val)

noncomputable def degree {n : ℕ} (T : Graph n) (u : Vertex n) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => T u v = true).card

/-- Connectivity via cuts. With the prescribed degrees the edge count is V−1. -/
def binary {n : ℕ} (T : Graph n) : Prop :=
  (∀ u, T u u = false) ∧ (∀ u v, T u v = T v u) ∧
  (∀ i : Fin n, degree T (.inl i) = 1) ∧
  (∀ j : Fin (n - 2), degree T (.inr j) = 3) ∧
  ∀ S : Set (Vertex n), S.Nonempty → Sᶜ.Nonempty →
    ∃ u ∈ S, ∃ v ∉ S, T u v = true

def isomorphic {n : ℕ} (T U : Graph n) : Prop :=
  ∃ f : Equiv.Perm (Vertex n),
    (∀ i : Fin n, f (.inl i) = .inl i) ∧ ∀ u v, T u v = U (f u) (f v)

def representsTrees {n : ℕ} (C : Finset (Graph n)) : Prop :=
  (∀ T ∈ C, binary T) ∧
  (∀ T, binary T → ∃ U ∈ C, isomorphic T U) ∧
  (∀ T ∈ C, ∀ U ∈ C, isomorphic T U → T = U)

noncomputable def edges {n : ℕ} (T : Graph n) : Finset (Vertex n × Vertex n) := by
  classical
  exact Finset.univ.filter fun e => T e.1 e.2 = true ∧ number e.1 < number e.2

def legal {n : ℕ} (r : ℕ) (T : Graph n) (p : Parameters n) : Prop :=
  ∀ e ∈ edges T, 0 < p e.1 e.2 ∧ p e.1 e.2 < 1 / (r : ℝ)

noncomputable def siteScore {n r : ℕ} (T : Graph n) (x : Column n r) : ℕ := by
  classical
  exact sInf {z | ∃ g : Vertex n → Fin r, (∀ i, g (.inl i) = x i) ∧
    (Finset.filter (fun e => g e.1 ≠ g e.2) (edges T)).card = z}

noncomputable def score {n r k : ℕ} (T : Graph n) (x : DataSet n r k) : ℕ :=
  ∑ i, siteScore T (x i)

noncomputable def siteLaw {n r : ℕ} (T : Graph n) (p : Parameters n)
    (x : Column n r) : ℝ := by
  classical
  exact ∑ g : Vertex n → Fin r, if ∀ i, g (.inl i) = x i then
    (1 / (r : ℝ)) * ∏ e ∈ edges T, (if g e.1 = g e.2 then
      1 - ((r : ℝ) - 1) * p e.1 e.2 else p e.1 e.2) else 0

noncomputable def correct {n r k : ℕ} (D : Rule n r k)
    (T : Graph n) (p : Parameters n) : ℝ :=
  ∑ x : DataSet n r k, (∏ i, siteLaw T p (x i)) * D x T

def stochastic {n r k : ℕ} (C : Finset (Graph n)) (D : Rule n r k) : Prop :=
  (∀ x, ∀ T, 0 ≤ D x T) ∧ (∀ x T, T ∉ C → D x T = 0) ∧ ∀ x, ∑ T ∈ C, D x T = 1

def admissible {n r k : ℕ} (C : Finset (Graph n)) (D : Rule n r k) : Prop :=
  ∀ F : Rule n r k, stochastic C F →
    (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) →
    ∀ T ∈ C, ∀ p, legal r T p → correct F T p = correct D T p

def minimumScore {n r k : ℕ} (C : Finset (Graph n)) (x : DataSet n r k) (T : Graph n) : Prop :=
  T ∈ C ∧ ∀ U ∈ C, score T x ≤ score U x

/-- An injection on C encodes any fixed total priority order. -/
def priorityChoice {n r k : ℕ} (C : Finset (Graph n)) (rank : Graph n → ℕ)
    (x : DataSet n r k) (T : Graph n) : Prop :=
  minimumScore C x T ∧ ∀ U, minimumScore C x U → rank T ≤ rank U

/-- Every neighborhood inside the legal box contains a strict improvement. Openness of
the strict-gain set follows separately by continuity of the finite polynomial risks. -/
def denseGain {n r k : ℕ} (T : Graph n) (D F : Rule n r k) : Prop :=
  ∀ p, legal r T p → ∀ ε : ℝ, 0 < ε → ∃ q, legal r T q ∧
    (∀ e ∈ edges T, |p e.1 e.2 - q e.1 e.2| < ε) ∧ correct D T q < correct F T q

open Finset
open scoped Classical
variable {n r k : ℕ}

def changes (T : Graph n) (g : Vertex n → Fin r) :=
  ((edges T).filter fun e => g e.1 ≠ g e.2).card

def cap (n : ℕ) := Fintype.card (Vertex n × Vertex n)

def factor (p : ℝ) (g : Vertex n → Fin r) (e : Vertex n × Vertex n) :=
  if g e.1 = g e.2 then 1 - ((r : ℝ) - 1) * p else p

def lower (n r : ℕ) := 1/(r:ℝ) * (1/2:ℝ)^cap n
def upper (n r : ℕ) := (Fintype.card (Vertex n → Fin r) : ℝ) * (1/(r:ℝ))

def likelihood (T : Graph n) (p : Parameters n) (x : DataSet n r k) :=
  ∏ i, siteLaw T p (x i)

def indexOf (rank : Graph n → ℕ) (L : ℕ) (T : Graph n) (x : DataSet n r k) :=
  L * score T x + rank T

def value (C : Finset (Graph n)) (D : Rule n r k) (x : DataSet n r k) (v : Graph n → ℝ) :=
  ∑ T ∈ C, v T * D x T

def direction (C : Finset (Graph n)) (D Z : Rule n r k) : Prop :=
  (∀ x T, T ∉ C → Z x T = 0) ∧ (∀ x, ∑ T ∈ C, Z x T = 0) ∧
  ∀ x T, D x T = 0 → 0 ≤ Z x T

def shifted (D Z : Rule n r k) (ε : ℝ) : Rule n r k :=
  fun x T => D x T + ε * Z x T

def improves (C : Finset (Graph n)) (Z : Rule n r k) : Prop :=
  (∀ T ∈ C, ∀ p, legal r T p → 0 ≤ correct Z T p) ∧
    ∃ T ∈ C, ∃ p, legal r T p ∧ 0 < correct Z T p

def tiedTest (C : Finset (Graph n)) (A B : Graph n) (Y : DataSet n r k → ℝ) : Prop :=
  ∀ x, Y x ≠ 0 → minimumScore C x A ∧ minimumScore C x B

def expectation (Y : DataSet n r k → ℝ) (T : Graph n) (p : Parameters n) :=
  ∑ x, likelihood T p x * Y x

def frequent (Y : DataSet n r k → ℝ) (T : Graph n) : Prop :=
  ∀ p, legal r T p → ∀ ε : ℝ, 0 < ε → ∃ q, legal r T q ∧
    (∀ e ∈ edges T, |p e.1 e.2 - q e.1 e.2| < ε) ∧ 0 < expectation Y T q

def signedTests (C : Finset (Graph n)) (r k : ℕ) : Prop :=
  ∀ A ∈ C, ∃ B ∈ C, A ≠ B ∧ ∃ Y : DataSet n r k → ℝ,
    tiedTest C A B Y ∧
    (∀ p, legal r A p → 0 ≤ expectation Y A p) ∧
    (∀ p, legal r B p → expectation Y B p ≤ 0) ∧ frequent Y A

def transfer (A B : Graph n) (Y : DataSet n r k → ℝ) : Rule n r k :=
  fun x T => (if A = T then Y x else 0) - (if B = T then Y x else 0)

def balanceOn (C : Finset (Graph n)) (Z : Rule n r k) : Prop :=
  (∀ x T, ¬ minimumScore C x T → Z x T = 0) ∧ (∀ x, ∑ T ∈ C, Z x T = 0)

def positiveOften (T : Graph n) (Z : Rule n r k) : Prop :=
  ∀ p, legal r T p → ∀ ε : ℝ, 0 < ε → ∃ q, legal r T q ∧
    (∀ e ∈ edges T, |p e.1 e.2 - q e.1 e.2| < ε) ∧ 0 < correct Z T q

abbrev Observable (n r : ℕ) := Column n r → ℝ

def moment (T : Graph n) (p : Parameters n) (f : Observable n r) :=
  ∑ x, siteLaw T p x * f x

def tensor (w : Fin k → Observable n r) (x : DataSet n r k) := ∏ i, w i (x i)

def place (m : ℕ) (a b c d : Observable n r) : Fin (m+3) → Observable n r :=
  Fin.cons a (Fin.cons b (Fin.cons c (fun _ => d)))

structure Contrast (n r : ℕ) where
  hc : Observable n r
  de : Observable n r
  hd : Observable n r
  ce : Observable n r
  pivot : Observable n r
  anchor : Observable n r

namespace Contrast
variable (J : Contrast n r)

def test (m : ℕ) (x : DataSet n r (m+3)) :=
  tensor (place m J.hc J.de J.pivot J.anchor) x +
    tensor (place m J.de J.hc J.pivot J.anchor) x -
    tensor (place m J.hd J.ce J.pivot J.anchor) x -
    tensor (place m J.ce J.hd J.pivot J.anchor) x

def minor (T : Graph n) (p : Parameters n) :=
  moment T p J.hc * moment T p J.de - moment T p J.hd * moment T p J.ce

end Contrast

structure Channel where
  b : ℝ
  t : ℝ
  ρ : ℝ
  h : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  h₀ : ℝ
  c₀ : ℝ
  d₀ : ℝ
  e₀ : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ
  positive : 0 < b ∧ 0 < t ∧ t < ρ ∧ ρ ≤ 1 ∧ 0 < h ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
    0 < h₀ ∧ 0 < c₀ ∧ 0 < d₀ ∧ 0 < e₀ ∧ 0 < v ∧ 0 < w ∧ 0 < z

namespace Channel
variable (L : Channel)

def left := L.ρ * L.h * L.c + (1-L.ρ) * L.h₀ * L.c₀
def right := L.ρ * L.d * L.e + (1-L.ρ) * L.d₀ * L.e₀
def gap := L.right * L.left - (L.t*L.c*L.e) * (L.t*L.h*L.d)
def multiplier := (L.v * L.right + L.t*L.w*L.c*L.e + L.t*L.z*L.c*L.d + L.ρ*L.v*L.w*L.z)/4

def models (J : Contrast n r) (T : Graph n) (p : Parameters n) : Prop :=
  moment T p J.hc = L.b*L.u*L.v*L.right ∧
  moment T p J.de = L.b*L.w*L.z*L.left ∧
  moment T p J.hd = L.b*L.t*L.u*L.w*L.c*L.e ∧
  moment T p J.ce = L.b*L.t*L.v*L.z*L.h*L.d ∧
  moment T p J.pivot = L.b*L.u*L.multiplier ∧
  0 < moment T p J.anchor

end Channel

structure Pattern where
  a : Bool
  c : Bool
  d : Bool
  e : Bool

def sign (x : Bool) : ℝ := if x then 1 else -1

namespace Pattern
variable (x : Pattern)

def plain := x.c = x.d ∧ x.d = x.e
def cost := if x.plain then 1 else 2
def key := if x.c = x.d then x.e == x.a else x.e != x.a
def side := decide (x.c = x.d)

def cross (y : Pattern) :=
  sign x.a * sign x.c * (sign y.d * sign y.e) +
  sign x.d * sign x.e * (sign y.a * sign y.c) -
  sign x.a * sign x.d * (sign y.c * sign y.e) -
  sign x.c * sign x.e * (sign y.a * sign y.d)

end Pattern

structure Observations (n r : ℕ) where
  read : Column n r → Option Pattern
  base : Column n r

namespace Observations
variable (O : Observations n r)

def entry (f : Pattern → ℝ) (x : Column n r) :=
  match O.read x with
  | none => (0:ℝ)
  | some a => f a

def contrast : Contrast n r where
  hc := O.entry fun a => sign a.a * sign a.c
  de := O.entry fun a => sign a.d * sign a.e
  hd := O.entry fun a => sign a.a * sign a.d
  ce := O.entry fun a => sign a.c * sign a.e
  pivot := O.entry fun a => if a.plain then sign a.a * sign a.c else 0
  anchor := fun x => if x = O.base then 1 else 0

def pair (x y : Column n r) :=
  O.contrast.hc x * O.contrast.de y + O.contrast.de x * O.contrast.hc y -
  O.contrast.hd x * O.contrast.ce y - O.contrast.ce x * O.contrast.hd y

end Observations

namespace Observations
variable (O : Observations n r)

def realizes (T : Graph n) :=
  siteScore T O.base = 1 ∧ ∀ x u, O.read x = some u → siteScore T x = u.cost

def restriction (U : Graph n) :=
  1 ≤ siteScore U O.base ∧ ∃ cherry : Bool → Bool, ∀ x u, O.read x = some u →
    u.cost ≤ siteScore U x ∨
      (¬ u.plain ∧ siteScore U O.base ≥ 2 ∧ u.cost ≤ siteScore U x + 1 ∧
        cherry u.key = u.side)

def tail (x : DataSet n r (k+3)) (i : Fin k) := x i.succ.succ.succ

end Observations

def Contrast.flip (J : Contrast n r) : Contrast n r where
  hc := J.hd
  de := J.ce
  hd := J.hc
  ce := J.de
  pivot := J.pivot
  anchor := J.anchor

def localPair (C : Finset (Graph n)) (A B : Graph n) (O : Observations n r) :=
  O.realizes A ∧ O.realizes B ∧ (∀ U ∈ C, O.restriction U) ∧
  (∀ p, legal r A p → ∃ L : Channel, L.models O.contrast A p) ∧
  (∀ p, legal r B p → ∃ L : Channel, L.models O.contrast.flip B p) ∧
  (∀ p, legal r A p → ∀ ε : ℝ, 0 < ε → ∃ q, legal r A q ∧
    (∀ e ∈ edges A, |p e.1 e.2 - q e.1 e.2| < ε) ∧
    ∃ L : Channel, L.models O.contrast A q ∧ L.u ≠ 0)

def experiments (C : Finset (Graph n)) (r : ℕ) :=
  ∀ A ∈ C, ∃ B ∈ C, A ≠ B ∧ ∃ O : Observations n r, localPair C A B O

section
variable {I : Type} [Fintype I]

def atBoundary (T : Graph n) (l : DataSet n r k → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p, legal r T p ∧ ∀ x, |likelihood T p x - l x| ≤ ε

def constantOn (tag : DataSet n r k → I) (C : Finset (Graph n)) :=
  ∀ T ∈ C, ∀ p, legal r T p → ∀ x y, tag x = tag y → likelihood T p x = likelihood T p y

def triangular (tag : DataSet n r k → I) (depth : I → ℕ) (C : Finset (Graph n)) :=
  ∀ x T, minimumScore C x T → ∃ S : Finset I, tag x ∈ S ∧
    (∀ j ∈ S, j ≠ tag x → depth j < depth (tag x)) ∧
    ∃ b : ℝ, 0 < b ∧ atBoundary T (fun y => if tag y ∈ S then b else 0)

def blockSum (tag : DataSet n r k → I) (Z : Rule n r k) (i : I) (T : Graph n) :=
  ∑ x ∈ univ.filter (fun y => tag y = i), Z x T

end

def unitSign (x : ℝ) : Prop := x = 1 ∨ x = -1

def deterministicMP (C : Finset (Graph n)) (D : Rule n r k) :=
  stochastic C D ∧ ∀ x, ∃ T, minimumScore C x T ∧ D x T = 1

def chooseOne (f : DataSet n r k → Graph n) : Rule n r k :=
  fun x T => if f x = T then 1 else 0

def twigPair (C : Finset (Graph n)) (A B : Graph n) (O : Observations n r) :=
  O.realizes A ∧ O.realizes B ∧ (∀ U ∈ C, O.restriction U) ∧
  (∀ p, legal r B p → ∃ L : Channel, L.models O.contrast.flip B p) ∧
  ∃ a ∈ edges A, ∃ b ∈ edges A, a ≠ b ∧
    ∀ p, legal r A p → ∃ L : Channel, L.models O.contrast A p ∧
      ∃ s : ℝ, 0 < s ∧ L.u = s * (p b.1 b.2 - p a.1 a.2)

def hasPairs (C : Finset (Graph n)) (r : ℕ) :=
  ∀ A ∈ C, ∃ B ∈ C, A ≠ B ∧ ∃ O : Observations n r, twigPair C A B O

end ParsimonyTies
