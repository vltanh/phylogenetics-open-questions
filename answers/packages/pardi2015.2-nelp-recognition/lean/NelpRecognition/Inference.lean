module

public import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

abbrev Clause (A : Type) := Set (A × Bool)
abbrev Formula (A : Type) := Set (Clause A)
abbrev Patterns (A T : Type) := Set (Finset A × T)

variable {A T : Type}

/-- A bit selects a weighted arc option. A pattern records a contained
tree's arc options together with its reduced tree. -/
def produces (W : Patterns A T) (s : A → Bool) (t : T) : Prop :=
  ∃ p : Finset A, (p,t) ∈ W ∧ ∀ a ∈ p, s a = true

def exactImage (W : Patterns A T) (S : Finset T) (s : A → Bool) : Prop :=
  ∀ t, produces W s t ↔ t ∈ S

def blocks (W : Patterns A T) (t : T) (B : Set A) : Prop :=
  ∀ p, (p,t) ∈ W → ∃ a ∈ p, a ∈ B

/-- Require each wanted tree and prohibit each unwanted embedding. -/
def requirements (W : Patterns A T) (S : Finset T) : Formula A :=
  {c | (∃ t ∈ S, ∃ B, blocks W t B ∧ c = {z | z.1 ∈ B ∧ z.2 = true}) ∨
       (∃ p t, (p,t) ∈ W ∧ t ∉ S ∧ c = {z | z.1 ∈ p ∧ z.2 = false})}

def holds (F : Formula A) (s : A → Bool) : Prop :=
  ∀ c ∈ F, ∃ a, (a,s a) ∈ c

/-- Distribute the disjunction of the two cofactors across their clauses. -/
def forget (a : A) (F : Formula A) : Formula A :=
  {r | ∃ c ∈ F, (a,false) ∉ c ∧ ∃ d ∈ F, (a,true) ∉ d ∧
       r = {z | z.1 ≠ a ∧ (z ∈ c ∨ z ∈ d)}}

def project : List A → Formula A → Formula A
  | [], F => F
  | a :: xs, F => project xs (forget a F)

def outside (xs : List A) (s t : A → Bool) : Prop :=
  ∀ a, a ∉ xs → s a = t a

/-- Lexicographic comparison in the stated order of arc options. -/
def before (s t : A → Bool) : List A → Prop
  | [] => True
  | a :: xs => (s a = true → t a = true) ∧ (s a = t a → before s t xs)

def recover (F : Formula A) : List A → (A → Bool) → (A → Bool)
  | [], s => s
  | a :: xs, s =>
    if holds (project xs F) (update s a false) then recover F xs (update s a false)
    else recover F xs (update s a true)

def representative (W : Patterns A T) (S : Finset T) (xs : List A) : A → Bool :=
  recover (requirements W S) xs (fun _ => false)

def loss (Y S : Finset T) : ℕ := (Y \ S).card + (S \ Y).card

end NelpRecognition
