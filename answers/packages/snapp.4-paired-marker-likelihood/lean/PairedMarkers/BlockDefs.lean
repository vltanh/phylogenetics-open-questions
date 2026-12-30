module

public import PairedMarkers.Defs

@[expose] public section
noncomputable section
namespace PairedMarkers
open Finset

variable {K S : Type} [Fintype K] [DecidableEq K]

def hist (l : List K) : K → ℕ :=
  fun a => (l.filter fun k => decide (k = a)).length

def multiplicity (x : K → ℕ) (a b : K) : ℝ :=
  if a = b then (Nat.choose (x a) 2 : ℝ) else (x a : ℝ) * (x b : ℝ) / 2

/-- A single population. Each chromosome type specifies the sites it carries.
A compatible merger carries their union. Other events act on one type. -/
structure Model (S K : Type) where
  carry : K → S → Bool
  combine : K → K → Option K
  c : ℝ
  accept : K → K → ℝ
  move : (K → ℕ) → Option (K → ℕ) → K → ℝ

def Model.Valid (M : Model S K) : Prop :=
  0 < M.c ∧ (∀ x y a, 0 ≤ M.move x y a) ∧
  (∀ a b, M.combine a b = M.combine b a) ∧
  (∀ a b d, M.combine a b = some d → ∀ s, M.carry d s = (M.carry a s || M.carry b s)) ∧
  (∀ a b, M.accept a b = M.accept b a) ∧ (∀ a b, 0 < M.accept a b ∧ M.accept a b ≤ 1)

abbrev Box (K : Type) (n : ℕ) := K → Fin (n+1)

def multisetOf {n : ℕ} (x : Box K n) : K → ℕ := fun a => (x a).val

def loadAt (M : Model S K) (x : K → ℕ) (s : S) : ℕ :=
  ∑ a : K, if M.carry a s then x a else 0

def update (x y : K → ℕ) (removed inserted : List K) : Prop :=
  ∀ a, y a + hist removed a = x a + hist inserted a

def collision (M : Model S K) (x : K → ℕ) (y : Option (K → ℕ)) (a b : K) : ℝ := by
  classical
  exact match M.combine a b, y with
  | none, none => M.c
  | some _, none => M.c * (1 - M.accept a b)
  | some d, some z => if update x z [a,b] [d] then M.c * M.accept a b else 0
  | _, _ => 0

def intensity (M : Model S K) (x : K → ℕ) (y : Option (K → ℕ)) : ℝ :=
  (∑ a, (x a : ℝ) * M.move x y a) +
  (∑ a, ∑ b, multiplicity x a b * collision M x y a b)

def Allowed {n : ℕ} (M : Model S K) (seen : S → Bool) (x : Box K n) : Prop :=
  ∀ s, if seen s then 1 ≤ loadAt M (multisetOf x) s ∧ loadAt M (multisetOf x) s ≤ n
       else loadAt M (multisetOf x) s = 0

def Stop {n : ℕ} (M : Model S K) (seen : S → Bool) (x : Box K n) : Prop :=
  ∀ s, loadAt M (multisetOf x) s = if seen s then 1 else 0

def rateMatrix {n : ℕ} (M : Model S K) (x y : Box K n) : ℝ := by
  classical
  exact if x = y then
    - (∑ z : Box K n, intensity M (multisetOf x) (some (multisetOf z))) -
      intensity M (multisetOf x) none
  else intensity M (multisetOf x) (some (multisetOf y))

abbrev Legal (n : ℕ) (M : Model S K) (seen : S → Bool) :=
  {x : Box K n // Allowed M seen x}

def Harmonic {n : ℕ} (M : Model S K) (seen : S → Bool) (b : ℝ)
    (h : Legal n M seen → ℝ) : Prop := by
  classical
  letI := Fintype.ofFinite (Legal n M seen)
  exact ∀ x, if Stop M seen x.val then h x = b
      else ∑ y : Legal n M seen, rateMatrix M x.val y.val * h y = 0

def paired (R : Rates) : Model Site Kind :=
  ⟨fun a s => (allele a s).isSome, union, R.coal, (fun _ _ => 1), singleRate R⟩

end PairedMarkers
