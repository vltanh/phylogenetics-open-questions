module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public noncomputable section
namespace SlowSites
open Finset Real
open scoped Classical

structure Layout (P : Type) where
  pairs : Finset P
  core : Finset P
  d : P → ℝ
  cross : P → P → Finset P
  meets : P → P → Prop
  lower : ℝ
  short : ℝ
  cap : ℝ
  far : ℝ
  volume : ℕ
  coreSub : core ⊆ pairs
  coreShort : ∀ x ∈ core, d x ≤ short
  positive : 0 < lower
  minDist : ∀ x ∈ pairs, lower ≤ d x
  crossShort : ∀ x ∈ pairs, ∀ y ∈ pairs, d x ≤ cap → d y ≤ cap →
    meets x y → ∃ z ∈ cross x y, d z ≤ cap
  packing : ∀ x ∈ pairs, (core.filter (fun y => ∃ z ∈ cross x y, d z ≤ far)).card ≤ volume

variable {P I Ω : Type}

structure Screen (D : Layout P) where
  mass : ℝ
  tol : ℝ
  pick : ℝ
  remove : ℝ
  positive : 0 < mass
  keepShort : pick + tol ≤ mass * exp (-D.short)
  rejectLong : exp (-D.cap) + tol < pick
  removeNear : remove + tol ≤ mass * exp (-D.cap)
  keepFar : exp (-D.far) + tol < remove

def PilotOK (D : Layout P) (C : Screen D) (q : P → ℝ) : Prop :=
  ∀ x, C.mass * exp (-D.d x) - C.tol ≤ q x ∧ q x ≤ exp (-D.d x) + C.tol

def blocks (D : Layout P) (C : Screen D) (q : P → ℝ) (x y : P) :=
  ∃ z ∈ D.cross x y, C.remove ≤ q z

structure Scan (D : Layout P) (C : Screen D) (q : P → ℝ) (S : Finset P) : Prop where
  valid : ∀ x ∈ S, x ∈ D.pairs ∧ C.pick ≤ q x
  remote : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬blocks D C q x y
  covers : ∀ y ∈ D.pairs, C.pick ≤ q y → ∃ x ∈ S, blocks D C q x y

structure Sparse (D : Layout P) (S : Finset P) : Prop where
  size : D.core.card ≤ S.card * D.volume
  bounds : ∀ x ∈ S, D.lower ≤ D.d x ∧ D.d x ≤ D.cap
  disjoint : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬D.meets x y

def profile (D : Layout P) (S : Finset P) (r : ℝ) := ∑ x ∈ S, exp (-(r * D.d x))

def selected [Fintype I] (z : I → ℝ) (width : ℝ) : Finset I :=
  univ.filter (fun i => ∀ j, z j ≤ z i + width)

def slow [Fintype I] (r : I → ℝ) : Finset I := univ.filter fun i => r i = 1

def separated (r : I → ℝ) (η : ℝ) : Prop := ∀ i, r i = 1 ∨ 1 + η ≤ r i

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  unit : ∑ x, w x = 1

variable [Fintype Ω]

def mean (μ : Law Ω) (X : Ω → ℝ) : ℝ := ∑ x, μ.w x * X x

def risk (μ : Law Ω) (E : Ω → Prop) := mean μ (fun x => if E x then 1 else 0)

def factors (μ : Law Ω) (S : Finset P) (X : P → Ω → ℝ) : Prop :=
  ∀ f : P → ℝ → ℝ, mean μ (fun x => ∏ i ∈ S, f i (X i x)) =
    ∏ i ∈ S, mean μ (fun x => f i (X i x))

def tail (n : ℕ) (t : ℝ) := 2 * exp (-(n:ℝ)*t^2/16)

structure Pilot {H J : Type} [Fintype H] [Fintype J] (D : Layout P) (C : Screen D)
    (μ : Law H) (X : P → J → H → ℝ) (a : P → ℝ) : Prop where
  trials : 0 < Fintype.card J
  tol : 0 < C.tol
  limit : C.tol ≤ 1
  law : ∀ x, C.mass * exp (-D.d x) ≤ a x ∧ a x ≤ exp (-D.d x)
  independent : ∀ x, factors μ univ (X x)
  expectation : ∀ x j, mean μ (X x j) = a x
  bounded : ∀ x j h, |X x j h - a x| ≤ 2

def empirical {H J : Type} [Fintype J] (X : P → J → H → ℝ) (h : H) (x : P) :=
  (∑ j, X x j h) / Fintype.card J

structure Panel (D : Layout P) (ν : Law Ω) (r : I → ℝ) (Y : I → P → Ω → ℝ) : Prop where
  independent : ∀ S, Sparse D S → ∀ i, factors ν S (Y i)
  expectation : ∀ i x, mean ν (Y i x) = exp (-(r i * D.d x))
  bounded : ∀ i x w, |Y i x w - exp (-(r i * D.d x))| ≤ 2

def choose [Fintype I] (S : Finset P) (Y : I → P → Ω → ℝ) (ε : ℝ) (w : Ω) :=
  selected (fun i => ∑ x ∈ S, Y i x w) (2*S.card*ε)

def flag (A : Ω → Prop) (w : Ω) : ℝ := if A w then 1 else 0

end SlowSites
