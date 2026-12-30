module

public import IndependentSwitching.Defs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {S F A : Type*} [Fintype S] [Fintype F] [Fintype A]

def productRows (M : Model (S × F) A) (P : Matrix S S ℝ) : Prop :=
  ∀ s f t g, M.transition (s,f) (t,g) = P s t * uniformWeight F

def averagedRows (M : Model (S × F) A) (s : S) (a : A) : ℝ :=
  uniformWeight F * ∑ f, M.emission (s,f) a

def distinguishable (M : Model (S × F) A) : Prop :=
  ∀ s t : S, s ≠ t → ∃ f : A → ℝ, ∀ r : F,
    ∑ a, M.emission (s,r) a * f a < ∑ a, M.emission (t,r) a * f a

def averagedModel (M : Model (S × F) A) (P : Matrix S S ℝ)
    (hn : ∀ s t, 0 ≤ P s t) (hp : ∀ s, ∑ t, P s t = 1)
    (hs : P.transpose = P) (he : ∀ s a, 0 ≤ averagedRows M s a)
    (hu : ∀ s, ∑ a, averagedRows M s a = 1) : Model S A where
  transition := P
  emission := averagedRows M
  transition_nonneg := hn
  transition_sum := hp
  transition_symm := hs
  emission_nonneg := he
  emission_sum := hu

end IndependentSwitching
