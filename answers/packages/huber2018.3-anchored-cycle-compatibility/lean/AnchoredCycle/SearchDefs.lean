module

public import AnchoredCycle.Defs

@[expose] public section

namespace AnchoredCycle.Search

variable {ι β γ : Type*}

/-- The leaves of a binary tree index local tests. -/
inductive Plan (ι : Type*) where
  | leaf : ι → Plan ι
  | join : Plan ι → Plan ι → Plan ι

def labels : Plan ι → List ι
  | .leaf i => [i]
  | .join l r => labels l ++ labels r

def slots (scope : ι → List β) (t : Plan ι) := (labels t).flatMap scope

def Local (scope : ι → List β) (test : ι → (β → γ) → Bool) : Prop :=
  ∀ i x y, (∀ p ∈ scope i, x p = y p) → test i x = test i y

variable [DecidableEq β]

/-- Assign one value per free variable and evaluate a continuation. -/
def chooseAny (D : β → List γ) : List β → (β → γ) → ((β → γ) → Bool) → Bool
  | [], x, k => k x
  | p :: ps, x, k => (D p).any fun v => chooseAny D ps (Function.update x p v) k

def freeVars (s : List β) (F : Finset β) : List β :=
  (s.filter fun p => p ∉ F).dedup

def shared (scope : ι → List β) (l r : Plan ι) (F : Finset β) : List β :=
  freeVars ((slots scope l).filter fun p => p ∈ slots scope r) F

/-- Known values on F are read from x. At a join both children see
the same choices on all their common variables. -/
def solve (scope : ι → List β) (test : ι → (β → γ) → Bool) (D : β → List γ) :
    Plan ι → Finset β → (β → γ) → Bool
  | .leaf i, F, x => chooseAny D (freeVars (scope i) F) x (test i)
  | .join l r, F, x =>
    let s := shared scope l r F
    chooseAny D s x fun z =>
      solve scope test D l (s.toFinset ∪ F) z && solve scope test D r (s.toFinset ∪ F) z

def Allowed (s : List β) (D : β → List γ) (F : Finset β) (x y : β → γ) : Prop :=
  ∀ p ∈ s, if p ∈ F then y p = x p else y p ∈ D p

def Meets (test : ι → (β → γ) → Bool) (t : Plan ι) (y : β → γ) : Prop :=
  ∀ i ∈ labels t, test i y = true

end AnchoredCycle.Search
