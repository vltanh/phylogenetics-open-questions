module
public import Mathlib
@[expose] public noncomputable section
namespace CherryCuts
open Finset
open scoped Classical

variable {L : Type*}

def crosses (S U : Finset L) : Prop :=
  (S ∩ U).Nonempty ∧ ¬ S ⊆ U

def apart (C : Finset L → Prop) (S T : Finset L) : Prop :=
  ∀ U, C U → crosses S U → ¬ crosses T U

def forks (C : Finset L → Prop) : Prop :=
  ∀ U, C U → 1 < U.card → ∃ P Q, C P ∧ C Q ∧ P ⊂ U ∧ Q ⊂ U ∧
    Disjoint P Q ∧ P ∪ Q = U

abbrev Ticket := Bool → Fin 3 → Bool

def total (f : Ticket) : ℕ :=
  (f false 0).toNat + (f false 1).toNat + (f false 2).toNat +
  (f true 0).toNat + (f true 1).toNat + (f true 2).toNat

structure Overlap (L : Type*) where
  C : Finset L → Prop
  D : Finset L → Prop
  far : Finset L
  group : Bool → Finset L
  pay : Ticket
  bad : Bool → Prop
  branch : forks C
  edge : C far
  meet : ∀ i, crosses (group i) far
  disjoint : Disjoint (group false) (group true)
  deep : 2 < far.card
  cover : ∀ i, pay i 2 = true → far ⊆ group false ∪ group true
  separate : ∀ i j, pay i j = true → apart C (group i ∩ far) (group (!i))
  oriented : ∀ i, pay i 0 = true → D (group i ∩ far)
  reduced : ∀ i, C (group i ∩ far) → D (group i ∩ far) → (group i ∩ far).card ≤ 1
  breaks : ∀ i, C (group i ∩ far) → 1 < (group i ∩ far).card → bad i
  cache : ∀ i, bad i → pay (!i) 0 = true → pay (!i) 2 = false

inductive Core where
  | stop
  | fork (l r : Core)

def Core.mass (x : ℝ) : Core → ℝ
  | .stop => x
  | .fork l r => x * (l.mass x + r.mass x)

def Core.rate (x : ℝ) (t : ℕ) := 2*x + (t:ℝ)*x^(t-1)

def invBase : ℝ := (1 + Real.sqrt 3)⁻¹

def separation (u v a b : ℕ) := min (1 + u + v) (a + b)

def probe (x : ℝ) (d e : ℕ) : ℝ :=
  if 1 < d then x^(min e 2) else 0

end CherryCuts
