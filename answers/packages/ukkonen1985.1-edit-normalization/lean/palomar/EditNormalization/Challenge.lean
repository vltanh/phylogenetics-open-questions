module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Weighted edits with adjacent transpositions

Restricted edits consume source and target prefixes once. Unrestricted edits may act in
arbitrary contexts, including on material changed by earlier edits. All costs are real.
-/
namespace EditNormalization

structure Costs where
  insertion : ℝ
  deletion : ℝ
  substitution : ℝ

/-- The costs of the three ordinary edit operations are nonnegative. -/
def Costs.Nonnegative (w : Costs) : Prop :=
  0 ≤ w.insertion ∧ 0 ≤ w.deletion ∧ 0 ≤ w.substitution

/-- An ordinary, noncrossing alignment, with its exact cost. Paid identity substitutions
are harmless but are allowed to keep the composition proof uniform. -/
inductive Basic {α : Type*} (w : Costs) : List α → List α → ℝ → Prop
  | nil : Basic w [] [] 0
  | keep (a : α) {x y : List α} {c : ℝ} : Basic w x y c →
      Basic w (a :: x) (a :: y) c
  | sub (a b : α) {x y : List α} {c : ℝ} : Basic w x y c →
      Basic w (a :: x) (b :: y) (w.substitution + c)
  | del (a : α) {x y : List α} {c : ℝ} : Basic w x y c →
      Basic w (a :: x) y (w.deletion + c)
  | ins (b : α) {x y : List α} {c : ℝ} : Basic w x y c →
      Basic w x (b :: y) (w.insertion + c)

/-- A restricted alignment. Each swap consumes two adjacent letters on each side. -/
inductive Restricted {α : Type*} (w : Costs) (τ : α → α → ℝ) :
    List α → List α → ℝ → Prop
  | nil : Restricted w τ [] [] 0
  | keep (a : α) {x y : List α} {c : ℝ} : Restricted w τ x y c →
      Restricted w τ (a :: x) (a :: y) c
  | sub (a b : α) {x y : List α} {c : ℝ} : Restricted w τ x y c →
      Restricted w τ (a :: x) (b :: y) (w.substitution + c)
  | del (a : α) {x y : List α} {c : ℝ} : Restricted w τ x y c →
      Restricted w τ (a :: x) y (w.deletion + c)
  | ins (b : α) {x y : List α} {c : ℝ} : Restricted w τ x y c →
      Restricted w τ x (b :: y) (w.insertion + c)
  | swap (a b : α) (hne : a ≠ b) {x y : List α} {c : ℝ} :
      Restricted w τ x y c → Restricted w τ (a :: b :: x) (b :: a :: y) (τ a b + c)

/-- One arbitrary-context edit. The letters and the context may have been edited earlier. -/
inductive Step {α : Type*} (w : Costs) (τ : α → α → ℝ) :
    List α → List α → ℝ → Prop
  | sub (l r : List α) (a b : α) :
      Step w τ (l ++ a :: r) (l ++ b :: r) w.substitution
  | del (l r : List α) (a : α) :
      Step w τ (l ++ a :: r) (l ++ r) w.deletion
  | ins (l r : List α) (b : α) :
      Step w τ (l ++ r) (l ++ b :: r) w.insertion
  | swap (l r : List α) (a b : α) (hne : a ≠ b) :
      Step w τ (l ++ a :: b :: r) (l ++ b :: a :: r) (τ a b)

/-- A finite unrestricted edit script, with its exact cost. -/
inductive Script {α : Type*} (w : Costs) (τ : α → α → ℝ) :
    List α → List α → ℝ → Prop
  | refl (x : List α) : Script w τ x x 0
  | cons {x y z : List α} {a b : ℝ} : Step w τ x y a → Script w τ y z b →
      Script w τ x z (a + b)

/-- Every unrestricted script has a restricted representative of no greater cost. -/
def Normalizes {α : Type*} (w : Costs) (τ : α → α → ℝ) : Prop :=
  ∀ x y c, Script w τ x y c → ∃ d, Restricted w τ x y d ∧ d ≤ c

/-- The exact cost at which an adjacent swap becomes redundant. -/
def swapThreshold (w : Costs) : ℝ := min (2 * w.substitution) (w.insertion + w.deletion)

/-- An alphabet on which every distinct pair has a third letter. -/
def HasThird (α : Type*) : Prop := ∀ a b : α, a ≠ b → ∃ c : α, c ≠ a ∧ c ≠ b

/-- Infima of the costs of finite scripts; under nonnegative costs these are finite. -/
noncomputable def unrestrictedDistance {α : Type*} (w : Costs) (τ : α → α → ℝ)
    (x y : List α) : ℝ := sInf {c | Script w τ x y c}

noncomputable def restrictedDistance {α : Type*} (w : Costs) (τ : α → α → ℝ)
    (x y : List α) : ℝ := sInf {c | Restricted w τ x y c}

end EditNormalization

namespace EditNormalization

/-- Every letter is one of the members of any distinct pair. This also allows
empty and singleton alphabets, where the condition is vacuous. -/
def BinaryAlphabet (α : Type*) : Prop :=
  ∀ a b : α, a ≠ b → ∀ c : α, c = a ∨ c = b

end EditNormalization

/-! Independent Palomar targets. Only these statements have placeholders. -/

namespace EditNormalizationChallenge

open EditNormalization

theorem script_normalizes {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Script w τ x y c) :
    ∃ d, Basic w x y d ∧ d ≤ c := by
  sorry

theorem normalizes_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (hα : HasThird α) :
    Normalizes w τ ↔ ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b := by
  sorry

theorem distances_eq_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) (hα : HasThird α) :
    (∀ x y : List α, restrictedDistance w τ x y = unrestrictedDistance w τ x y) ↔
      ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b := by
  sorry

theorem uniform_distances_eq_iff {α : Type*} [Nontrivial α] {w : Costs}
    (hw : w.Nonnegative) (T : ℝ) (hT : 0 ≤ T) (hα : HasThird α) :
    (∀ x y : List α, restrictedDistance w (fun _ _ => T) x y =
      unrestrictedDistance w (fun _ _ => T) x y) ↔ swapThreshold w ≤ T := by
  sorry

theorem witness_restrictedDistance {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    restrictedDistance w τ [a,b] [b,c,a] = w.insertion + swapThreshold w := by
  sorry

theorem cheap_swap_obstruction {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ht : τ a b < swapThreshold w) :
    Script w τ [a,b] [b,c,a] (τ a b + w.insertion) ∧
      ¬ ∃ k, Restricted w τ [a,b] [b,c,a] k ∧ k ≤ τ a b + w.insertion := by
  sorry
theorem binary_normalizes_of_threshold {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b) :
    Normalizes w τ := by
  sorry

theorem binary_normalizes_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) :
    Normalizes w τ ↔ ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b := by
  sorry

theorem binary_distances_eq_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) :
    (∀ x y : List α, restrictedDistance w τ x y = unrestrictedDistance w τ x y) ↔
      ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b := by
  sorry

theorem binary_uniform_distances_eq_iff {α : Type*} [Nontrivial α] {w : Costs}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative) (T : ℝ) (hT : 0 ≤ T) :
    (∀ x y : List α, restrictedDistance w (fun _ _ => T) x y =
      unrestrictedDistance w (fun _ _ => T) x y) ↔
        min w.substitution ((w.insertion + w.deletion) / 2) ≤ T := by
  sorry

theorem binary_witness_restrictedDistance {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (a b : α) (hab : a ≠ b) :
    restrictedDistance w τ [a,a,b] [b,a,a] = swapThreshold w := by
  sorry

end EditNormalizationChallenge
