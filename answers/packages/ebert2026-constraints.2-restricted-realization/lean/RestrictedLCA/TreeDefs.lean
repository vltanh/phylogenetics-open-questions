module

public import RestrictedLCA.Defs

@[expose] public noncomputable section

open scoped Classical

namespace RestrictedLCA

abbrev Rows (X : Type) := (X × X) → (X × X) → Kind → Prop

def Here {X : Type} (S : Finset X) (p q : X × X) : Prop :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ q.1 ∈ S ∧ q.2 ∈ S

def Stable {X : Type} (R : Rows X) (S : Finset X) (part : X → Set X) : Prop :=
  ∀ p q k, R p q k → Here S p q → closedUnderRule part p q k

def finest {X : Type} (R : Rows X) (S : Finset X) (x : X) : Set X :=
  {y | ∀ part : X → Set X, Stable R S part → part x = part y}

def block {X : Type} (S : Finset X) (part : X → Set X) (x : X) : Finset X :=
  S.filter (fun y => part x = part y)

def Divides {X : Type} (S : Finset X) (part : X → Set X) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, part x ≠ part y

/-- A recursive partition tree. At a fork, rows within a child are deferred to it. -/
inductive Builds {X : Type} (R : Rows X) (greedy : Bool) : Finset X → Prop
  | tip {S : Finset X} (h : S.card ≤ 1)
      (ok : ∀ p q k, R p q k → Here S p q → rootOK k (some .equal)) : Builds R greedy S
  | fork {S : Finset X} (part : X → Set X) (h : Divides S part)
      (ok : ∀ p q k, R p q k → Here S p q → rootOK k (atRoot part p q))
      (choice : greedy = true → part = finest R S)
      (children : ∀ x ∈ S, Builds R greedy (block S part x)) : Builds R greedy S

end RestrictedLCA
