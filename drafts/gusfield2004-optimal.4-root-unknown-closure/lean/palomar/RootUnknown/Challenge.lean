import Mathlib

namespace RootUnknown

universe u v

def Optimal {A : Type u} (P : A → Prop) (cost : A → ℕ) : Option A → Prop
  | none => ∀ x, ¬ P x
  | some x => P x ∧ ∀ y, P y → cost x ≤ cost y

def chooseBest {A : Type u} (cost : A → ℕ) : Option A → Option A → Option A
  | none, b => b
  | a, none => a
  | some a, some b => if cost a ≤ cost b then some a else some b

def scan {R : Type u} {N : Type v}
    (cost : R × N → ℕ) (solve : R → Option (R × N)) :
    List R → Option (R × N)
  | [] => none
  | r :: rs => chooseBest cost (solve r) (scan cost solve rs)

def GlobalSpec {A : Type u} (G W : A → Prop) (cost : A → ℕ) : Option A → Prop
  | none => ∀ x, ¬ G x
  | some x => G x ∧ ∀ y, W y → cost x ≤ cost y

end RootUnknown

namespace RootUnknown.Palomar
open RootUnknown
universe u v

theorem chooseBest_spec {A : Type u} (P Q : A → Prop) (cost : A → ℕ)
    (a b : Option A) (ha : Optimal P cost a) (hb : Optimal Q cost b) :
    Optimal (fun x => P x ∨ Q x) cost (chooseBest cost a b) := by
  sorry

theorem scan_spec {R : Type u} {N : Type v} (G : R × N → Prop)
    (cost : R × N → ℕ) (solve : R → Option (R × N))
    (hs : ∀ r, Optimal (fun p => p.1 = r ∧ G p) cost (solve r))
    (roots : List R) :
    Optimal (fun p => p.1 ∈ roots ∧ G p) cost (scan cost solve roots) := by
  sorry

theorem root_unknown_global {R : Type u} {N : Type v}
    (G W : R × N → Prop) (cost : R × N → ℕ)
    (solve : R → Option (R × N)) (roots : List R)
    (hs : ∀ r, Optimal (fun p => p.1 = r ∧ G p) cost (solve r))
    (hroot : ∀ p, G p → ∃ q, q.1 ∈ roots ∧ G q ∧ cost q ≤ cost p)
    (hglobal : (∃ p, G p) → ∃ p, G p ∧ ∀ q, W q → cost p ≤ cost q) :
    GlobalSpec G W cost (scan cost solve roots) := by
  sorry

end RootUnknown.Palomar
