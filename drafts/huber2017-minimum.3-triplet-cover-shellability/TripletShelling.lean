module

public import Mathlib.Tactic

@[expose] public section

namespace TripletShelling

variable {X : Type*}

def Triangle (E : X → X → Prop) (a b c : X) : Prop := E a b ∧ E a c ∧ E b c
def DiamondFree (E : X → X → Prop) : Prop :=
  ∀ a b x y, Triangle E a b x → Triangle E a b y → x=y

/-- A shelling can begin by inserting xy from common pivots a,b exactly if
their five measured cords support the required quartet configuration. -/
def HasStep (E : X → X → Prop) (canSplit : X → X → X → X → Prop) : Prop :=
  ∃ a b x y, x ≠ y ∧ ¬ E x y ∧ Triangle E a b x ∧ Triangle E a b y ∧ canSplit a b x y

theorem no_step_for_any_tree (E : X → X → Prop) (noDiamond : DiamondFree E)
    (canSplit : X → X → X → X → Prop) : ¬ HasStep E canSplit := by
  rintro ⟨a,b,x,y,ne,_,h,k,_⟩
  exact ne (noDiamond a b x y h k)

def adjoin (E : X → X → Prop) (K : X → Prop) (a b : X) :=
  E a b ∨ (a ≠ b ∧ K a ∧ K b)

theorem adjoin_symm {E : X → X → Prop} (sym : ∀ x y, E x y → E y x) (K : X → Prop) :
    ∀ x y, adjoin E K x y → adjoin E K y x := by
  unfold adjoin
  grind

theorem adjoin_irrefl {E : X → X → Prop} (irr : ∀ x, ¬ E x x) (K : X → Prop) :
    ∀ x, ¬ adjoin E K x x := by simp [adjoin,irr]

/-- When no two vertices of K have a common old neighbor, a triangle created
by filling K is entirely inside K. -/
theorem triangle_local {E : X → X → Prop} {K : X → Prop} (sym : ∀ x y, E x y → E y x)
    (sep : ∀ a b, K a → K b → a≠b → ∀ x, E a x → E b x → False)
    {a b c : X} (h : Triangle (adjoin E K) a b c) :
    Triangle E a b c ∨ (K a ∧ K b ∧ K c) := by
  unfold Triangle adjoin at *
  rcases h with ⟨h₁,h₂,h₃⟩
  rcases h₁ with e₁|⟨n₁,k₁,k₂⟩ <;> rcases h₂ with e₂|⟨n₂,k₁',k₃⟩ <;>
    rcases h₃ with e₃|⟨n₃,k₂',k₃'⟩ <;> grind

/-- Adding a single triangle whose pairs have neither an old edge nor a
common old neighbor preserves the one-common-neighbor condition. -/
theorem diamond_adjoin {E : X → X → Prop} {K : X → Prop}
    (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬E x x) (df : DiamondFree E)
    (dis : ∀ a b, K a → K b → ¬E a b)
    (sep : ∀ a b, K a → K b → a≠b → ∀ x, E a x → E b x → False)
    (tiny : ∀ a b x y, K a → K b → K x → K y → a≠b →
      a≠x → b≠x → a≠y → b≠y → x=y) : DiamondFree (adjoin E K) := by
  intro a b x y hx hy
  have ir := adjoin_irrefl irr K
  have dx : a≠b ∧ a≠x ∧ b≠x := by unfold Triangle at hx; grind
  have dy : a≠y ∧ b≠y := by unfold Triangle at hy; grind
  rcases triangle_local sym sep hx with ox|kx <;> rcases triangle_local sym sep hy with oy|ky
  · exact df _ _ _ _ ox oy
  · exact (dis _ _ ky.1 ky.2.1 ox.1).elim
  · exact (dis _ _ kx.1 kx.2.1 oy.1).elim
  · exact tiny _ _ _ _ kx.1 kx.2.1 kx.2.2 ky.2.2 dx.1 dx.2.1 dx.2.2 dy.1 dy.2

end TripletShelling
