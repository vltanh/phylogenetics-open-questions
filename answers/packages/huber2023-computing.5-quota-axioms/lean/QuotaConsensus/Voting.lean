module

public import QuotaConsensus.Defs

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace QuotaConsensus

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]


abbrev Profile (α ι : Type*) := ι → System α
abbrev Rule (α ι : Type*) := Profile α ι → System α
abbrev Families (ι : Type*) := Bool → Finset ι → Prop

def Ballots (P : Profile α ι) : Prop := ∀ i, Compatible (P i)

def kind (a : SP α) : Bool := decide (a.2 ≠ ∅)

def votes (P : Profile α ι) (a : SP α) : Finset ι := univ.filter fun i => a ∈ P i

structure Principles (R : Rule α ι) : Prop where
  safe : ∀ P, Ballots P → Compatible (R P)
  unanimous : ∀ F, Compatible F → R (fun _ => F) = F
  neutral : ∀ P Q, Ballots P → Ballots Q → ∀ a b, Valid a → Valid b →
    kind a = kind b → votes P a = votes Q b → (a ∈ R P ↔ b ∈ R Q)

def Represents (R : Rule α ι) (W : Families ι) : Prop :=
  ∀ P, Ballots P → ∀ a, a ∈ R P ↔ Valid a ∧ W (kind a) (votes P a)

structure Admissible (W : Families ι) : Prop where
  full : W true univ
  pair : ∀ A B, W false A → W false B → ∃ i, i ∈ A ∧ i ∈ B
  triple : ∀ A B C, W true A → W true B → W true C → ∃ i, i ∈ A ∧ i ∈ B ∧ i ∈ C
  cross : ∀ A B, W true A → A ⊆ B → W false B

def elect (W : Families ι) (P : Profile α ι) : System α :=
  univ.filter fun a => Valid a ∧ W (kind a) (votes P a)

def induced (R : Rule α ι) (b : Bool) (A : Finset ι) : Prop :=
  ∃ P a, Ballots P ∧ Valid a ∧ kind a = b ∧ votes P a = A ∧ a ∈ R P

def Anonymous (R : Rule α ι) : Prop :=
  ∀ P, Ballots P → ∀ σ : Equiv.Perm ι, R (P ∘ σ) = R P

def Responsive (R : Rule α ι) : Prop :=
  ∀ P Q, Ballots P → Ballots Q → ∀ a, votes P a ⊆ votes Q a → a ∈ R P → a ∈ R Q

def SymmetricVotes (W : Families ι) : Prop :=
  ∀ b A B, A.card = B.card → W b A → W b B

def Upward (W : Families ι) : Prop :=
  ∀ b A B, A ⊆ B → W b A → W b B

def thresholds (ι : Type*) (s t : ℕ) : Families ι :=
  fun b A => (if b then t else s) ≤ A.card

def Feasible (m s t : ℕ) : Prop :=
  m < 2 * s ∧ 2 * m < 3 * t ∧ s ≤ t ∧ t ≤ m

def majority (ι : Type*) [Fintype ι] : Families ι :=
  fun b A => if b then 2 * Fintype.card ι < 3 * A.card else Fintype.card ι < 2 * A.card

def Strict (R : Rule α ι) : Prop :=
  ∀ P, Ballots P → ∀ a, a ∈ R P ↔ ∀ i, a ∈ P i

def pool [DecidableEq ι] (P : Profile α ι) (i j k : ι) : System α :=
  if k = i ∨ k = j then P i ∩ P j else P k

def Pooling [DecidableEq ι] (R : Rule α ι) : Prop :=
  ∀ P, Ballots P → ∀ i j, R (pool P i j) = R P

variable {β : Type*} [DecidableEq β] (e : α ↪ β)

def liftPair (a : SP α) : SP β := (a.1.map e, a.2.map e)

variable [Fintype β]

def extendBallot (F : System α) : System β :=
  insert (univ, ∅) ((univ.image fun x : β => (({x}, ∅) : SP β)) ∪ F.image (liftPair e))

end QuotaConsensus
