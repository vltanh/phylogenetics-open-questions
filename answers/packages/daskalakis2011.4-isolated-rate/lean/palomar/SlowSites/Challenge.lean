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

namespace SlowSitesChallenge
open SlowSites Finset Real

theorem thinning {P : Type} (D : Layout P) (C : Screen D) (q : P → ℝ)
    (S : Finset P) (ok : PilotOK D C q) (run : Scan D C q S) : Sparse D S := by
  sorry

theorem margin {P : Type} (D : Layout P) (S : Finset P) (h : Sparse D S)
    (η r : ℝ) (pos : 0 < η) (fast : 1+η ≤ r) :
    S.card * (exp (-D.cap) * (1 - exp (-(η*D.lower)))) ≤
      profile D S 1 - profile D S r := by
  sorry

theorem classify {P I : Type} [Fintype I] (D : Layout P) (S : Finset P) (h : Sparse D S)
    (r z : I → ℝ) (η ε : ℝ) (pos : 0 < η) (sep : separated r η)
    (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (enough : 0 < S.card) (someSlow : (slow r).Nonempty)
    (ok : ∀ i, |z i - profile D S (r i)| ≤ S.card * ε) :
    selected z (2 * S.card * ε) = slow r := by
  sorry

theorem concentration {Ω I : Type} [Fintype Ω] (μ : Law Ω) (S : Finset I)
    (X : I → Ω → ℝ) (a : I → ℝ) (t : ℝ)
    (ind : factors μ S X) (avg : ∀ i ∈ S, mean μ (X i) = a i)
    (low : ∀ i ∈ S, ∀ x, |X i x - a i| ≤ 2) (pos : 0 < t) (sm : t ≤ 1) :
    risk μ (fun x => S.card * t < |(∑ i ∈ S, X i x) - ∑ i ∈ S, a i|) ≤ tail S.card t := by
  sorry

theorem pilotBound {P H J : Type} [Fintype P] [Fintype H] [Fintype J]
    (D : Layout P) (C : Screen D) (μ : Law H) (X : P → J → H → ℝ) (a : P → ℝ)
    (h : Pilot D C μ X a) :
    risk μ (fun w => ¬ PilotOK D C (empirical X w)) ≤
      Fintype.card P * tail (Fintype.card J) C.tol := by
  sorry

theorem selectionBound {P I Ω : Type} [Fintype I] [Fintype Ω]
    (D : Layout P) (ν : Law Ω) (r : I → ℝ) (Y : I → P → Ω → ℝ)
    (model : Panel D ν r Y) (S : Finset P) (h : Sparse D S)
    (η ε : ℝ) (pos : 0 < η) (sep : separated r η) (lo : 0 < ε) (hi : ε ≤ 1)
    (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (enough : 0 < S.card) (someSlow : (slow r).Nonempty) :
    risk ν (fun w => choose S Y ε w ≠ slow r) ≤ Fintype.card I * tail S.card ε := by
  sorry

theorem transfer {P I H J Ω : Type} [Fintype P] [Fintype I] [Fintype H] [Fintype J]
    [Fintype Ω] (D : Layout P) (C : Screen D) (μ : Law H) (X : P → J → H → ℝ)
    (a : P → ℝ) (hp : Pilot D C μ X a) (ν : Law Ω) (r : I → ℝ)
    (Y : I → P → Ω → ℝ) (model : Panel D ν r Y)
    (S : H → Finset P) (run : ∀ w, Scan D C (empirical X w) (S w))
    (m : ℕ) (manyPairs : m * D.volume ≤ D.core.card) (nonzero : 0 < D.volume)
    (ample : 0 < m) (η ε : ℝ) (pos : 0 < η) (sep : separated r η)
    (lo : 0 < ε) (hi : ε ≤ 1) (width : 4*ε < exp (-D.cap) * (1 - exp (-(η*D.lower))))
    (someSlow : (slow r).Nonempty)
    (fails : Finset I → Ω → Prop) (δ : ℝ) (oracle : risk ν (fails (slow r)) ≤ δ) :
    mean μ (fun w => risk ν (fun x => fails (choose (S w) Y ε x) x)) ≤
      Fintype.card P * tail (Fintype.card J) C.tol + (Fintype.card I * tail m ε + δ) := by
  sorry

theorem shortfall {I Ω : Type} [Fintype I] [Fintype Ω] (μ : Law Ω) (A : I → Ω → Prop)
    (p : ℝ) (pos : 0 < p) (hi : p ≤ 1)
    (ind : factors μ univ (fun i => flag (A i))) (freq : ∀ i, p ≤ risk μ (A i)) :
    risk μ (fun x => (∑ i, flag (A i) x) < Fintype.card I * (p/2)) ≤
    tail (Fintype.card I) (p/2) := by
  sorry

theorem amplify {I Ω : Type} [Fintype I] [Fintype Ω] (μ : Law Ω)
    (A : I → Ω → Prop) (s : ℝ) (hs : 4 ≤ s)
    (ind : factors μ univ (fun i => flag (A i)))
    (each : ∀ i, risk μ (A i) ≤ exp (-s)) :
    risk μ (fun x => (Fintype.card I:ℝ) ≤ 2 * ∑ i, flag (A i) x) ≤
      exp (-(Fintype.card I:ℝ) * s / 4) := by
  sorry

theorem lengthBound (k a n t r : ℝ) (ha : 0 ≤ a) (hn : 0 < n)
    (cap : k ≤ a*n) (rounding : r ≤ 1 + t/n) (non : 0 ≤ r) :
    r*k ≤ a*(n+t) := by
  sorry

theorem binaryFactors {Ω P : Type} [Fintype Ω] (μ : Law Ω) (S : Finset P)
    (X : P → Ω → ℝ) (sign : ∀ i x, |X i x| = 1)
    (moments : ∀ T ⊆ S, mean μ (fun x => ∏ i ∈ T, X i x) = ∏ i ∈ T, mean μ (X i)) :
    factors μ S X := by
  sorry

theorem pathPanel {I Ω P E : Type} [Fintype Ω] (D : Layout P) (μ : Law Ω)
    (r : I → ℝ) (edge : E → ℝ) (path : P → Finset E) (Z : I → E → Ω → ℝ)
    (lengths : ∀ p, D.d p = ∑ e ∈ path p, edge e)
    (avoid : ∀ x y, ¬D.meets x y → Disjoint (path x) (path y))
    (one : ∀ i e w, |Z i e w| = 1)
    (ind : ∀ i T, mean μ (fun w => ∏ e ∈ T, Z i e w) =
       ∏ e ∈ T, exp (-(r i * edge e))) :
    Panel D μ r (fun i x w => ∏ e ∈ path x, Z i e w) := by
  sorry

end SlowSitesChallenge
