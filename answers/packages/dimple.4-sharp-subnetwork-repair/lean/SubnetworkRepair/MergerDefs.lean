module

public import SubnetworkRepair.Model

set_option autoImplicit false

@[expose] public section

namespace SubnetworkRepairDraft

structure Merger (I A N G R : Type*) where
  record : N → I → A
  guide : N → G
  legal : I → A → Prop
  valid : ∀ n i, legal i (record n i)
  event : N → R → Prop
  support : N → R → Finset I

variable {I A N G R : Type*} [DecidableEq I] [DecidableEq A]

def kept (active : Finset I) (truth observed : I → A) : Finset I :=
  active \ differing active truth observed

def Merger.feasible (p : Merger I A N G R) (active : Finset I) (observed : I → A)
    (g : G) (n : N) (selected : Finset I) : Prop :=
  p.guide n = g ∧ selected ⊆ kept active (p.record n) observed ∧
    ∀ r, p.event n r → ∃ i ∈ selected, i ∈ p.support n r

def Merger.eligible (p : Merger I A N G R) (active : Finset I) (observed : I → A)
    (g : G) (n : N) : Prop :=
  p.feasible active observed g n (kept active (p.record n) observed)

def Merger.winner (p : Merger I A N G R) (active : Finset I) (w : I → ℝ)
    (score : N → ℝ) (observed : I → A) (g : G) (n : N) : Prop :=
  p.eligible active observed g n ∧
  ∀ m, p.eligible active observed g m →
    errorCost active w (p.record n) observed ≤ errorCost active w (p.record m) observed ∧
    (errorCost active w (p.record n) observed = errorCost active w (p.record m) observed →
       score m ≤ score n)

def Merger.uniform (p : Merger I A N G R) (active : Finset I) (w : I → ℝ)
    (score : N → ℝ) (B : ℝ) : Prop :=
  ∀ n observed, (∀ i, p.legal i (observed i)) →
    errorCost active w (p.record n) observed ≤ B →
    ∀ m, p.winner active w score observed (p.guide n) m ↔ m = n

def Merger.reserves (p : Merger I A N G R) (active : Finset I) (w : I → ℝ)
    (B : ℝ) : Prop :=
  ∀ n r, p.event n r → B < weightOn w (p.support n r ∩ active) ∨
    ∃ i ∈ p.support n r ∩ active, ∀ a, p.legal i a → a = p.record n i

def Merger.separated (p : Merger I A N G R) (active : Finset I) (w : I → ℝ)
    (B : ℝ) : Prop :=
  ∀ a b, a ≠ b → p.guide a = p.guide b →
    ¬ ∃ side ⊆ differing active (p.record a) (p.record b),
      weightOn w side ≤ B ∧
      weightOn w (differing active (p.record a) (p.record b) \ side) ≤ B

def Merger.mutableEvents (p : Merger I A N G R) : Prop :=
  ∀ n r, p.event n r → ∀ i ∈ p.support n r, ∃ a, p.legal i a ∧ a ≠ p.record n i

def jointMerger [Fintype I] (record : N → I → A) (guide : N → G)
    (legal : I → A → Prop) (valid : ∀ n i, legal i (record n i))
    (ok : N → Finset I → Prop) : Merger I A N G (Finset I) where
  record := record
  guide := guide
  legal := legal
  valid := valid
  event n C := ¬ok n C
  support _ C := Finset.univ \ C

end SubnetworkRepairDraft
