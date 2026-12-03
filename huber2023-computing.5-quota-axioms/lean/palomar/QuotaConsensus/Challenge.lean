module

public import Mathlib

@[expose] public section

namespace QuotaConsensus

abbrev SP (α : Type*) := Finset α × Finset α
abbrev System (α : Type*) := Finset (SP α)

def Valid {α : Type*} [DecidableEq α] (a : SP α) : Prop :=
  a.1.Nonempty ∧ Disjoint a.1 a.2

def Below {α : Type*} [DecidableEq α] (a b : SP α) : Prop :=
  a ≠ b ∧ (a.1 ∪ a.2 ⊆ b.1 ∨ a.1 ∪ a.2 ⊆ b.2 ∨
    (a.1 ⊂ b.1 ∧ a.2 = b.2 ∧ a.2 ≠ ∅))

def ExactlyOne (a b c d : Prop) : Prop :=
  (a ∧ ¬b ∧ ¬c ∧ ¬d) ∨ (b ∧ ¬a ∧ ¬c ∧ ¬d) ∨
  (c ∧ ¬a ∧ ¬b ∧ ¬d) ∨ (d ∧ ¬a ∧ ¬b ∧ ¬c)

def PairOK {α : Type*} [DecidableEq α] (a b : SP α) : Prop :=
  ExactlyOne (Below a b) (Below b a)
    (Disjoint (a.1 ∪ a.2) (b.1 ∪ b.2))
    (Disjoint a.1 b.1 ∧ a.2 = b.2 ∧ a.2 ≠ ∅)

def Forbidden {α : Type*} [DecidableEq α] (a b c : SP α) : Prop :=
  a.2 = b.2 ∧ b.2 = c.2 ∧ a.2 ≠ ∅ ∧ Disjoint a.1 b.1 ∧
    (a.1 ∪ b.1 ⊆ c.1 ∨ Disjoint (a.1 ∪ b.1) c.1)

def stem {α : Type*} (a : SP α) : SP α := (a.2, ∅)

structure Compatible {α : Type*} [Fintype α] [DecidableEq α]
    (F : System α) : Prop where
  valid : ∀ a ∈ F, Valid a
  root : (Finset.univ, ∅) ∈ F
  tips : ∀ x : α, ({x}, ∅) ∈ F
  stems : ∀ a ∈ F, a.2 ≠ ∅ → stem a ∈ F
  pairs : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → PairOK a b
  triples : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬Forbidden a b c

def Weights {ι : Type*} [Fintype ι] (w : ι → ℚ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

noncomputable def support {α ι : Type*} [DecidableEq α] [Fintype ι]
    (P : ι → System α) (w : ι → ℚ) (a : SP α) : ℚ :=
  ∑ i, if a ∈ P i then w i else 0

def quota {α : Type*} [DecidableEq α] (p q : ℚ) (a : SP α) : ℚ :=
  if a.2 = ∅ then p else q

noncomputable def consensus {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (P : ι → System α) (w : ι → ℚ) (p q : ℚ) : System α :=
  Finset.univ.filter (fun a => quota p q a < support P w a)

def complete {α : Type*} [DecidableEq α] (F : System α) : System α :=
  F ∪ (F.filter (fun a => a.2 ≠ ∅)).image stem

def prune {α : Type*} [DecidableEq α] (F : System α) : System α :=
  F.filter (fun a => a.2 = ∅ ∨ stem a ∈ F)

def Universal (p q : ℚ) : Prop :=
  ∀ (n m : ℕ) (P : Fin m → System (Fin n)) (w : Fin m → ℚ),
    Weights w → (∀ i, Compatible (P i)) → Compatible (consensus P w p q)


open Finset

def base : System (Fin 4) :=
  {(univ, ∅), ({0}, ∅), ({1}, ∅), ({2}, ∅), ({3}, ∅)}

def ta : SP (Fin 4) := ({0, 1}, ∅)

def tb : SP (Fin 4) := ({1, 2}, ∅)

def ra : SP (Fin 4) := ({0}, {3})

def rb : SP (Fin 4) := ({1}, {3})

def rc : SP (Fin 4) := ({2}, {3})

def dep : SP (Fin 4) := ({0}, {1, 2})

def depOther : SP (Fin 4) := ({3}, {1, 2})

def depCluster : SP (Fin 4) := ({0, 1, 2}, ∅)

def treeA : System (Fin 4) := insert ta base

def treeB : System (Fin 4) := insert tb base

def omitA : System (Fin 4) := insert rb (insert rc base)

def omitB : System (Fin 4) := insert ra (insert rc base)

def omitC : System (Fin 4) := insert ra (insert rb base)

def dependency : System (Fin 4) := insert dep (insert (stem dep) base)

def dependencyCluster : System (Fin 4) := insert depCluster dependency

def dependencyOther : System (Fin 4) := insert depOther dependency

def distinctProfile (i : Fin 4) : System (Fin 4) :=
  if i = 0 then dependency else if i = 1 then dependencyCluster
  else if i = 2 then dependencyOther else base

def quarters (_ : Fin 4) : ℚ := 1 / 4

end QuotaConsensus

namespace QuotaConsensusChallenge
open QuotaConsensus

theorem universal_iff {p q : ℚ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Universal p q ↔ (1 / 2 ≤ p ∧ 2 / 3 ≤ q ∧ p ≤ q) := by
  sorry

theorem consensus_compatible {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {P : ι → System α} {w : ι → ℚ}
    (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hpq : p ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    Compatible (consensus P w p q) := by
  sorry

theorem canonical_repairs {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {P : ι → System α} {w : ι → ℚ}
    (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    let F := consensus P w p q
    Compatible (complete F) ∧ Compatible (prune F) ∧
    F ⊆ complete F ∧ prune F ⊆ F ∧
    (∀ G, Compatible G → F ⊆ G → complete F ⊆ G) ∧
    (∀ G, Compatible G → G ⊆ F → G ⊆ prune F) := by
  sorry

theorem published_lemma_counterexample :
    ¬Compatible (consensus distinctProfile quarters (3 / 4) (2 / 3)) := by
  sorry

theorem distinctProfile_ok : ∀ i, Compatible (distinctProfile i) := by
  sorry

theorem distinctProfile_injective : Function.Injective distinctProfile := by
  sorry

theorem quarters_ok : Weights quarters := by
  sorry

end QuotaConsensusChallenge
