module

public import TomCompletion.Defs
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
namespace TomCompletion

noncomputable section

inductive Tripod where
  | r | a | b | c
  deriving DecidableEq, Fintype

inductive Boundary where
  | r | c | d | j | k | y | u
  deriving DecidableEq, Fintype

inductive Star where
  | r | t | a | b | c
  deriving DecidableEq, Fintype

def Star.meet : Star → Star → Star
  | .r => fun | .r => .r | .t => .r | .a => .r | .b => .r | .c => .r
  | .t => fun | .r => .r | .t => .t | .a => .t | .b => .t | .c => .t
  | .a => fun | .r => .r | .t => .t | .a => .a | .b => .t | .c => .t
  | .b => fun | .r => .r | .t => .t | .a => .t | .b => .b | .c => .t
  | .c => fun | .r => .r | .t => .t | .a => .t | .b => .t | .c => .c

instance : LE Star := ⟨fun first second => first.meet second = first⟩

instance : DecidableLE Star :=
  fun first second => inferInstanceAs (Decidable (first.meet second = first))

instance : SemilatticeInf Star where
  le_refl := by decide +kernel
  le_antisymm := by decide +kernel
  le_trans := by decide +kernel
  inf := Star.meet
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel

instance : OrderBot Star where
  bot := .r
  bot_le := by decide +kernel

def Star.label : Tripod → Star
  | .r => .r
  | .a => .a
  | .b => .b
  | .c => .c

def Star.origins : Star → ℕ
  | .r => 0
  | .t => 5
  | .a => 8
  | .b => 8
  | .c => 8

inductive Refined where
  | r | t | v | a | b | c
  deriving DecidableEq, Fintype

def Refined.meet : Refined → Refined → Refined
  | .r => fun | .r => .r | .t => .r | .v => .r | .a => .r | .b => .r | .c => .r
  | .t => fun | .r => .r | .t => .t | .v => .t | .a => .t | .b => .t | .c => .t
  | .v => fun | .r => .r | .t => .t | .v => .v | .a => .v | .b => .v | .c => .t
  | .a => fun | .r => .r | .t => .t | .v => .v | .a => .a | .b => .v | .c => .t
  | .b => fun | .r => .r | .t => .t | .v => .v | .a => .v | .b => .b | .c => .t
  | .c => fun | .r => .r | .t => .t | .v => .t | .a => .t | .b => .t | .c => .c

instance : LE Refined := ⟨fun first second => first.meet second = first⟩

instance : DecidableLE Refined :=
  fun first second => inferInstanceAs (Decidable (first.meet second = first))

instance : SemilatticeInf Refined where
  le_refl := by decide +kernel
  le_antisymm := by decide +kernel
  le_trans := by decide +kernel
  inf := Refined.meet
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel

instance : OrderBot Refined where
  bot := .r
  bot_le := by decide +kernel

def Refined.label : Tripod → Refined
  | .r => .r
  | .a => .a
  | .b => .b
  | .c => .c

def Refined.origins : Refined → ℕ
  | .r => 0
  | .t => 4
  | .v => 4
  | .a => 7
  | .b => 7
  | .c => 7

inductive Reticulate where
  | r | z | p | q | c | d | v | s | t | j | i | k | y | u
  deriving DecidableEq, Fintype

def Reticulate.meet : Reticulate → Reticulate → Reticulate
  | .r => fun | .r => .r | .z => .r | .p => .r | .q => .r | .c => .r | .d => .r | .v => .r | .s => .r | .t => .r | .j => .r | .i => .r | .k => .r | .y => .r | .u => .r
  | .z => fun | .r => .r | .z => .z | .p => .z | .q => .z | .c => .z | .d => .z | .v => .z | .s => .z | .t => .z | .j => .z | .i => .z | .k => .z | .y => .z | .u => .z
  | .p => fun | .r => .r | .z => .z | .p => .p | .q => .z | .c => .p | .d => .z | .v => .p | .s => .p | .t => .p | .j => .p | .i => .p | .k => .p | .y => .p | .u => .p
  | .q => fun | .r => .r | .z => .z | .p => .z | .q => .q | .c => .z | .d => .q | .v => .q | .s => .q | .t => .q | .j => .q | .i => .q | .k => .q | .y => .q | .u => .q
  | .c => fun | .r => .r | .z => .z | .p => .p | .q => .z | .c => .c | .d => .z | .v => .p | .s => .p | .t => .p | .j => .p | .i => .c | .k => .c | .y => .c | .u => .p
  | .d => fun | .r => .r | .z => .z | .p => .z | .q => .q | .c => .z | .d => .d | .v => .q | .s => .q | .t => .q | .j => .q | .i => .q | .k => .d | .y => .q | .u => .q
  | .v => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .p | .d => .q | .v => .v | .s => .v | .t => .v | .j => .v | .i => .v | .k => .v | .y => .v | .u => .v
  | .s => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .p | .d => .q | .v => .v | .s => .s | .t => .v | .j => .s | .i => .s | .k => .s | .y => .s | .u => .v
  | .t => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .p | .d => .q | .v => .v | .s => .v | .t => .t | .j => .t | .i => .v | .k => .v | .y => .t | .u => .t
  | .j => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .p | .d => .q | .v => .v | .s => .s | .t => .t | .j => .j | .i => .s | .k => .s | .y => .j | .u => .t
  | .i => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .c | .d => .q | .v => .v | .s => .s | .t => .v | .j => .s | .i => .i | .k => .i | .y => .i | .u => .v
  | .k => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .c | .d => .d | .v => .v | .s => .s | .t => .v | .j => .s | .i => .i | .k => .k | .y => .i | .u => .v
  | .y => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .c | .d => .q | .v => .v | .s => .s | .t => .t | .j => .j | .i => .i | .k => .i | .y => .y | .u => .t
  | .u => fun | .r => .r | .z => .z | .p => .p | .q => .q | .c => .p | .d => .q | .v => .v | .s => .v | .t => .t | .j => .t | .i => .v | .k => .v | .y => .t | .u => .u

instance : LE Reticulate := ⟨fun first second => first.meet second = first⟩

instance : DecidableLE Reticulate :=
  fun first second => inferInstanceAs (Decidable (first.meet second = first))

instance : SemilatticeInf Reticulate where
  le_refl := by decide +kernel
  le_antisymm := by decide +kernel
  le_trans := by decide +kernel
  inf := Reticulate.meet
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel

instance : OrderBot Reticulate where
  bot := .r
  bot_le := by decide +kernel

def Reticulate.label : Boundary → Reticulate
  | .r => .r
  | .c => .c
  | .d => .d
  | .j => .j
  | .k => .k
  | .y => .y
  | .u => .u

def Reticulate.origins : Reticulate → ℕ
  | .r => 0
  | .z => 12
  | .p => 12
  | .q => 12
  | .c => 12
  | .d => 12
  | .v => 0
  | .s => 12
  | .t => 12
  | .j => 12
  | .i => 12
  | .k => 12
  | .y => 12
  | .u => 12

def Reticulate.alternate : Reticulate → ℕ
  | .r => 0
  | .z => 13
  | .p => 9
  | .q => 9
  | .c => 14
  | .d => 14
  | .v => 6
  | .s => 11
  | .t => 8
  | .j => 14
  | .i => 10
  | .k => 12
  | .y => 12
  | .u => 13

def treeData : Tripod → Tripod → ℕ
  | .r => fun | .r => 0 | .a => 14 | .b => 14 | .c => 12
  | .a => fun | .r => 14 | .a => 0 | .b => 15 | .c => 17
  | .b => fun | .r => 14 | .a => 15 | .b => 0 | .c => 17
  | .c => fun | .r => 12 | .a => 17 | .b => 17 | .c => 0

def networkData : Boundary → Boundary → ℕ
  | .r => fun | .r => 0 | .c => 36 | .d => 36 | .j => 71 | .k => 97 | .y => 107 | .u => 59
  | .c => fun | .r => 36 | .c => 0 | .d => 47 | .j => 61 | .k => 61 | .y => 71 | .u => 49
  | .d => fun | .r => 36 | .c => 47 | .d => 0 | .j => 61 | .k => 61 | .y => 97 | .u => 49
  | .j => fun | .r => 71 | .c => 61 | .d => 61 | .j => 0 | .k => 72 | .y => 36 | .u => 37
  | .k => fun | .r => 97 | .c => 61 | .d => 61 | .j => 72 | .k => 0 | .y => 60 | .u => 83
  | .y => fun | .r => 107 | .c => 71 | .d => 97 | .j => 36 | .k => 60 | .y => 0 | .u => 73
  | .u => fun | .r => 59 | .c => 49 | .d => 49 | .j => 37 | .k => 83 | .y => 73 | .u => 0

variable {I V : Type*} [SemilatticeInf V]

def natDistance [Fintype V] [DecidableLE V] (h : V → ℕ) (v w : V) : ℕ :=
  ∑ u, if (u ≤ v ∧ ¬ u ≤ w) ∨ (u ≤ w ∧ ¬ u ≤ v) then h u else 0

def natDepth [Fintype V] [DecidableLE V] (h : V → ℕ) (v : V) : ℕ :=
  ∑ u, if u ≤ v then h u else 0

def natGap [OrderBot V] (h : V → ℕ) (m : ℕ) : Prop :=
  h ⊥ = 0 ∧ (∀ v, 0 < h v → m ≤ h v) ∧ ∀ v, v ≠ ⊥ →
    ((0 < h v ∧ ∃ p, OneParent p v) ∨
      ∃ p q, TwoParents p q v ∧ 0 < h p ∧ 0 < h q)

def scaleOrigin (h : V → ℕ) (t : ℝ) (v : V) : ℝ := h v * t

def closeNat [Fintype V] [DecidableLE V] (α : I → V)
    (h : V → ℕ) (D : I → I → ℕ) : Prop :=
  ∀ a b, natDistance h (α a) (α b) ≤ D a b + 1 ∧ D a b ≤ natDistance h (α a) (α b) + 1

/-- A labelled TOM model in the closed ball of radius t around the scaled table. -/
def fits [Fintype V] [OrderBot V] (α : I → V) (r : I)
    (h : V → ℕ) (m : ℕ) (D : I → I → ℕ) (t : ℝ) : Prop :=
  Function.Injective α ∧ α r = ⊥ ∧ Base (Set.range α) ∧ BreadthTwo (V := V) ∧
  TomOrigins (scaleOrigin h t) ∧ PositiveGap (scaleOrigin h t) (m * t) ∧
  ∀ a b, |D a b * t - originDistance (scaleOrigin h t) (α a) (α b)| ≤ t

end

end TomCompletion
