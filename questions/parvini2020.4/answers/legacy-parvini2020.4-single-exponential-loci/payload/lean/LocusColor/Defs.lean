import Mathlib

namespace LocusColor

universe u v w

-- BEGIN SHARED DEFINITIONS
def Rainbow {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (c : V → C) (e : E) : Prop :=
  ∀ a, ∃ x, I e x ∧ c x = a

def NoRainbow {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (c : V → C) : Prop :=
  ∀ e, ¬ Rainbow I c e

def Feasible {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (L : V → C → Prop) : Prop :=
  ∃ c : V → C, Function.Surjective c ∧ (∀ x, L x (c x)) ∧ NoRainbow I c

def Palette {V : Type u} {E : Type v} {C : Type w}
    (I : E → V → Prop) (L : V → C → Prop) (m : E → C)
    (x : V) (a : C) : Prop :=
  L x a ∧ ∀ e, I e x → a ≠ m e

noncomputable def AllowedVertices {V : Type u} {E : Type v} {C : Type w}
    [Fintype V] (I : E → V → Prop) (L : V → C → Prop) (m : E → C)
    (a : C) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => Palette I L m x a)

def CandidatePass {V : Type u} {E : Type v} {C : Type w}
    [Fintype V] [DecidableEq V]
    (I : E → V → Prop) (L : V → C → Prop) (m : E → C) : Prop :=
  (∀ x, ∃ a, Palette I L m x a) ∧
    ∀ S : Finset C, S.card ≤ (S.biUnion (AllowedVertices I L m)).card

def Decisive {V : Type u} {E : Type v}
    (I : E → V → Prop) : Prop :=
  ∀ c : V → Fin 4, Function.Surjective c → ∃ e, Rainbow I c e

def WorkBound (n k q : ℕ) : ℕ :=
  q ^ k * (q * (n * k + n) + q ^ 2 * n + 1)
-- END SHARED DEFINITIONS

end LocusColor
