module

public import AnchoredHybrids.InputDefs

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

def Slimmer {V U : Type*} [DecidableEq V] [Fintype V] [DecidableEq U] [Fintype U]
    (h : DAG V) (g : DAG U) : Prop :=
  HybridCount h ≤ HybridCount g ∧ Level h ≤ Level g

def markLimit (n : ℕ) : ℕ := n * n + n + 1

def hybridLimit (m : ℕ) : ℕ := m + m * m * m * m

def siteLimit (m : ℕ) : ℕ := (m + hybridLimit m) * (1 + hybridLimit m)

def certificateLimit (n : ℕ) : ℕ := siteLimit (markLimit n)

end AnchoredHybridsDraft
