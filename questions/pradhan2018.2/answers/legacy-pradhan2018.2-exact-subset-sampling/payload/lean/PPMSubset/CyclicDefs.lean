import Mathlib

/-!
Definitions for the source-reviewed, uncompiled root-component draft.
The root is `none`; `some x` is an ordinary vertex.
-/

open scoped BigOperators

namespace PPMSubset.Cyclic
noncomputable section

local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite sequence of parent steps ends at the distinguished root. -/
inductive Reaches (p : α → Option α) : Option α → Prop
  | root : Reaches p none
  | step (x : α) : Reaches p (p x) → Reaches p (some x)

def Closed (S : Finset α) (p : α → Option α) : Prop :=
  ∀ x ∈ S, ∀ y, p x = some y → y ∈ S

def Normalized (S : Finset α) (p : α → Option α) : Prop :=
  ∀ x, x ∉ S → p x = none

def Children (S : Finset α) (p : α → Option α) (v : Option α) : Finset α :=
  S.filter (fun x => p x = v)

def Local (a : Option α → Finset α → Prop) (S : Finset α)
    (p : α → Option α) : Prop :=
  ∀ v ∈ S, a (some v) (Children S p (some v))

structure BValid (a : Option α → Finset α → Prop) (S : Finset α)
    (p : α → Option α) : Prop where
  closed : Closed S p
  normalized : Normalized S p
  admissible : Local a S p
  root_admissible : a none (Children S p none)

structure AValid (a : Option α → Finset α → Prop) (S : Finset α)
    (p : α → Option α) : Prop where
  closed : Closed S p
  normalized : Normalized S p
  admissible : Local a S p
  no_root : ∀ x ∈ S, p x ≠ none

structure TreeValid (a : Option α → Finset α → Prop) (S : Finset α)
    (p : α → Option α) : Prop where
  base : BValid a S p
  reaches : ∀ x ∈ S, Reaches p (some x)

def Component (S : Finset α) (p : α → Option α) : Finset α := by
  classical
  exact S.filter (fun x => Reaches p (some x))

def Restrict (T : Finset α) (p : α → Option α) (x : α) : Option α :=
  if x ∈ T then p x else none

def Glue (T : Finset α) (f g : α → Option α) (x : α) : Option α :=
  if x ∈ T then f x else g x

abbrev BMaps (a : Option α → Finset α → Prop) (S : Finset α) :=
  {p : α → Option α // BValid a S p}

abbrev AMaps (a : Option α → Finset α → Prop) (S : Finset α) :=
  {p : α → Option α // AValid a S p}

abbrev Trees (a : Option α → Finset α → Prop) (S : Finset α) :=
  {p : α → Option α // TreeValid a S p}

abbrev Pieces (a : Option α → Finset α → Prop) (S : Finset α) :=
  (T : {T : Finset α // T ⊆ S}) × (Trees a T.val × AMaps a (S \ T.val))

def ACount (a : Option α → Finset α → Prop) (S : Finset α) : ℕ :=
  Fintype.card (AMaps a S)

def BCount (a : Option α → Finset α → Prop) (S : Finset α) : ℕ :=
  Fintype.card (BMaps a S)

def TreeCount (a : Option α → Finset α → Prop) (S : Finset α) : ℕ :=
  Fintype.card (Trees a S)

def ProperCount (a : Option α → Finset α → Prop) (S : Finset α) : ℕ :=
  ∑ T : {T : Finset α // T ⊆ S},
    if T.val = S then 0 else TreeCount a T.val * ACount a (S \ T.val)

end
end PPMSubset.Cyclic
