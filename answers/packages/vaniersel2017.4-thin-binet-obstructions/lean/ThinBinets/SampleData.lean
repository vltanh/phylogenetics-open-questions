module

public import ThinBinets.Types

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {F C : Type} [Field F] [Fintype F]

abbrev FieldSize (F : Type) [Fintype F] : ℝ := (Fintype.card F : ℝ)

def line (u : F × F) (i : F) := u.1 * i + u.2

def estimate (I : Finset F) (u : F × F) (h : F → ℝ) :=
  FieldSize F / I.card * ∑ i ∈ I, h (line u i)

def bilateral (w : Reward F) (p : Plan C) (x y : F) (c d : C) :=
  w x y (p.call c d) + w y x (p.call d c)

def before (w : Reward F) (p : Plan C) (idx : F → ℕ) (a : F → C) (x : F) (c : C) :=
  ∑ y, if idx y < idx x then bilateral w p x y c (a y) else 0

def after (w : Reward F) (p : Plan C) (idx : F → ℕ) (b : F → C) (x : F) (c : C) (y : F) :=
  if idx x < idx y then bilateral w p x y c (b y) else 0

def approxChoice (w : Reward F) (p : Plan C) (idx : F → ℕ) (I : Finset F)
    (u : F × F) (guess : F → C) (a : F → C) (x : F) (c : C) :=
  before w p idx a x c + estimate I u (after w p idx guess x c)

def Greedy (w : Reward F) (p : Plan C) (idx : F → ℕ) (I : Finset F)
    (u : F × F) (guess a : F → C) :=
  ∀ x c, approxChoice w p idx I u guess a x c ≤ approxChoice w p idx I u guess a x (a x)

def Wins (w : Reward F) (C : Type) (idx : F → ℕ) (I : Finset F) (t : Plan F) :=
  ∀ (p : Plan C) (u : F × F) (guess : F → C), ∃ a : F → C,
    Greedy w p idx I u guess a ∧ score w (p.pull a) ≤ score w t

def deviation (I : Finset F) (u : F × F) (h : F → ℝ) :=
  |estimate I u h - ∑ y, h y|

def bias (g : F → ℝ) (x : F) := g x - (∑ y, g y) / FieldSize F

def PathTable (C : Type) : Type :=
  {r : C → C → Fin 3 // ∃ p : Plan C, p.call = r}

instance tableFinite (C : Type) [Fintype C] : Fintype (PathTable C) := by
  unfold PathTable
  infer_instance

abbrev Trial (F C : Type) (I : Finset F) := PathTable C × (F × F) × (I → C)

def Tested (w : Reward F) (C : Type) (idx : F → ℕ) (I : Finset F) (run : Trial F C I → Plan F) :=
  ∀ i, ∃ (p : Plan C) (guess a : F → C),
    p.call = i.1.val ∧
    (∀ x : F, (∃ j : I, line i.2.1 (j:F) = x) →
      ∃ j : I, line i.2.1 (j:F) = x ∧ guess x = i.2.2 j) ∧
    Greedy w p idx I i.2.1 guess a ∧ run i = p.pull a

end
end ThinBinets
