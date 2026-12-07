module

public import Mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace BoundedSwitch

structure Placement (H : Type) where
  edge : H × H
  atEndpoint : Bool

structure Landing (H : Type) where
  donor : H × H
  receiver : H × H
  atEndpoint : Bool

abbrev Signature (H P : Type) := P → P → Option (Landing H)

def Vertical {H : Type} (hostArc : H → H → Prop) (start finish : Placement H) : Prop :=
  (start.atEndpoint = false ∧ start.edge = finish.edge) ∨
    Relation.ReflTransGen hostArc start.edge.2 finish.edge.1

def Switching {H P : Type} (parasiteArc : P → P → Prop) (sig : Signature H P)
    (p : P) : Prop :=
  ∃ q s, parasiteArc p q ∧ sig p q = some s

def LocalChronology {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (image : P → Placement H) : Prop :=
  (∀ p, hostArc (image p).edge.1 (image p).edge.2) ∧
  ∀ p q, parasiteArc p q →
    match sig p q with
    | none => Vertical hostArc (image p) (image q)
    | some s =>
        hostArc s.receiver.1 s.receiver.2 ∧
        (image p).edge = s.donor ∧ (image p).atEndpoint = false ∧
        ¬ Vertical hostArc (image p) (image q) ∧
        Vertical hostArc ⟨s.receiver, s.atEndpoint⟩ (image q)

def TimingWindow {H : Type} (date : H → ℝ) (edge : H × H) (isEndpoint : Bool)
    (value : ℝ) : Prop :=
  date edge.1 < value ∧ (if isEndpoint then value = date edge.2 else value < date edge.2)

def ReducedTiming {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (host : H → ℝ) (switch : P → ℝ) : Prop :=
  (∀ x y, hostArc x y → host x < host y) ∧
  (∀ p q s, parasiteArc p q → sig p q = some s →
    TimingWindow host s.donor false (switch p) ∧
    TimingWindow host s.receiver s.atEndpoint (switch p)) ∧
  ∀ p q, Switching parasiteArc sig p → Switching parasiteArc sig q →
    Relation.TransGen parasiteArc p q → switch p < switch q

def FullTiming {H P : Type} (hostArc : H → H → Prop) (parasiteArc : P → P → Prop)
    (sig : Signature H P) (image : P → Placement H) (host : H → ℝ) (parasite : P → ℝ) :
    Prop :=
  (∀ x y, hostArc x y → host x < host y) ∧
  (∀ p q, parasiteArc p q → parasite p < parasite q) ∧
  (∀ p, TimingWindow host (image p).edge (image p).atEndpoint (parasite p)) ∧
  ∀ p q s, parasiteArc p q → sig p q = some s →
    TimingWindow host s.receiver s.atEndpoint (parasite p)

def LowerBound (k d : Nat) (dup paidSwitch : ℝ) : ℝ :=
  ((k + 1 : Nat) : ℝ) * (dup + paidSwitch) +
    (((k + d - 1) / (d - 1) : Nat) : ℝ) * dup

def Charges (d : Nat) (dup paidSwitch : ℝ) (switched parents : Nat) (score : ℝ) : Prop :=
  switched ≤ (d - 1) * parents ∧
  (switched : ℝ) * (dup + paidSwitch) + (parents : ℝ) * dup ≤ score

end BoundedSwitch
