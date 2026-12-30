module

public import CommonLevelOne.Defs

@[expose] public section

namespace CommonLevelOne

variable {V W : Type}

def members (E : W → Equation V) (u : Option V) : Set (Option V) :=
  { v | ∃ b, SignedWalk E u v b }

noncomputable def pick (s : Set (Option V)) : Option V := by
  classical
  exact if none ∈ s then none else if h : s.Nonempty then h.choose else none

noncomputable def leader (E : W → Equation V) (u : Option V) : Option V :=
  pick (members E u)

def Feasible (E : W → Equation V) (σ : V → Bool) : Prop :=
  ∀ e, (E e).Holds σ

def Balanced (E : W → Equation V) : Prop :=
  ∀ u, ¬ SignedWalk E u u true

abbrev FreeVisible (E : W → Equation V) (see : V → Prop) :=
  {u : Option V // u ≠ none ∧ ∃ v, see v ∧ leader E (some v) = u}

noncomputable def flipBy (E : W → Equation V) (σ : V → Bool) (f : Option V → Bool) :
    V → Bool :=
  fun v => Bool.xor (σ v) (f (leader E (some v)))

noncomputable def classCost (E : W → Equation V) (σ : V → Bool)
    (cost : V → Bool → ℚ) (S : Finset V) (u : Option V) (bit : Bool) : ℚ := by
  classical
  exact ∑ v ∈ S with leader E (some v) = u, cost v (Bool.xor (σ v) bit)

noncomputable def cheapest (E : W → Equation V) (σ : V → Bool)
    (cost : V → Bool → ℚ) (S : Finset V) (u : Option V) : Bool := by
  classical
  exact if u = none then false else decide (classCost E σ cost S u true < classCost E σ cost S u false)

end CommonLevelOne
