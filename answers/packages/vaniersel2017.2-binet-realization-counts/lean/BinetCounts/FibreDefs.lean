module

public import BinetCounts.BridgeDefs

@[expose] public section
namespace BinetCounts

open Finset

abbrev Edges := ℕ → ℕ → Prop
abbrev Taxa := Finset ℕ
abbrev Bipart := Taxa × Taxa

def Fits (E : Edges) (X : Taxa) (xs : List ℕ) (R : Edges) : Prop :=
  xs.Nodup ∧ xs.toFinset = X ∧ ∀ a b, R a b ↔ a ∈ X ∧ b ∈ X ∧ E a b

def networkAt (E : Edges) (X : Taxa) (n : Net) : Prop :=
  Fits E X n.labels n.rel ∧ n.Canonical

def forestAt (E : Edges) (X : Taxa) (l : List Net) : Prop :=
  Fits E X (labelsList l) (relList l) ∧ canonicalList l

def sideAt (E : Edges) (X : Taxa) (s : Side) : Prop :=
  Fits E X (labelsList (s.head :: s.leftTail) ++ labelsList s.right)
      (fun a b => relList (s.head :: s.leftTail) a b ∨ relList s.right a b) ∧
    canonicalList (s.head :: s.leftTail) ∧ canonicalList s.right ∧
    MinBefore (labelsList (s.head :: s.leftTail)).toFinset (labelsList s.right).toFinset

def Cross (E : Edges) (serial : Bool) (A B : Taxa) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, (E a b ↔ serial = true) ∧ ¬ E b a

def Split (E : Edges) (X : Taxa) (serial : Bool) (A B : Taxa) : Prop :=
  Disjoint A B ∧ A ∪ B = X ∧ Cross E serial A B

inductive Mode
  | fork
  | gall
  | cons
  | sides

def Mode.serial : Mode → Bool
  | .gall => true
  | _ => false

def Mode.extra : Mode → Taxa → Taxa → Prop
  | .fork, A, B => MinBefore A B ∧ B.Nonempty
  | .gall, A, B => A.Nonempty ∧ B.Nonempty
  | .cons, A, _ => A.Nonempty
  | .sides, A, B => MinBefore A B

def cuts (E : Edges) [DecidableRel E] (X : Taxa) (mode : Mode) : Finset Bipart := by
  have : ∀ A B : Taxa, Decidable (Split E X mode.serial A B ∧ mode.extra A B) := by
    intro A B
    unfold Split Cross
    cases mode <;> simp only [Mode.extra, MinBefore] <;> infer_instance
  exact (X.powerset ×ˢ X.powerset).filter
    (fun p => Split E X mode.serial p.1 p.2 ∧ mode.extra p.1 p.2)

def leafLabels (E : Edges) [DecidableRel E] (X : Taxa) :=
  X.filter fun a => X = {a} ∧ ¬ E a a

def convolve (C : Finset Bipart) (f g : Taxa → ℕ) :=
  ∑ p ∈ C, f p.1 * g p.2

structure Counts where
  ordinary : ℕ
  forest : ℕ
  side : ℕ

def nextOrdinary (E : Edges) [DecidableRel E] (prev : Taxa → Counts) (X : Taxa) :=
  (leafLabels E X).card +
  convolve (cuts E X .fork) (fun A => (prev A).ordinary) (fun B => (prev B).ordinary) +
  convolve (cuts E X .gall) (fun A => (prev A).side) (fun B => (prev B).ordinary)

def nextForest (E : Edges) [DecidableRel E] (prev : Taxa → Counts) (X : Taxa) :=
  (if X = ∅ then 1 else 0) +
  convolve (cuts E X .cons) (nextOrdinary E prev) (fun B => (prev B).forest)

def nextCounts (E : Edges) [DecidableRel E] (prev : Taxa → Counts) (X : Taxa) : Counts :=
  ⟨nextOrdinary E prev X, nextForest E prev X,
    convolve (cuts E X .sides) (nextForest E prev) (nextForest E prev)⟩

def table (E : Edges) [DecidableRel E] : ℕ → Taxa → Counts
  | 0 => nextCounts E (fun _ => ⟨0,0,0⟩)
  | d+1 => nextCounts E (table E d)

def countNetworks (E : Edges) [DecidableRel E] (X : Taxa) : ℕ :=
  (table E X.card X).ordinary

def Counted {α : Type} (P : α → Prop) (n : ℕ) : Prop :=
  ∃ s : Finset α, s.card = n ∧ ∀ x, x ∈ s ↔ P x

def combineRel (serial : Bool) (left right : Taxa) (P Q : Edges) : Edges :=
  fun a b => P a b ∨ Q a b ∨ (serial = true ∧ a ∈ left ∧ b ∈ right)

def Join {α β γ : Type} (C : Finset Bipart) (P : Taxa → α → Prop) (Q : Taxa → β → Prop)
    (make : α → β → γ) (z : γ) : Prop :=
  ∃ p ∈ C, ∃ a b, P p.1 a ∧ Q p.2 b ∧ make a b = z

def grouped : List Net → List Net → Side
  | a :: l, r => ⟨a,l,r⟩
  | [], r => ⟨.leaf 0,[],r⟩

def leafAt (E : Edges) [DecidableRel E] (X : Taxa) (n : Net) : Prop :=
  ∃ a ∈ leafLabels E X, Net.leaf a = n

def emptyAt (X : Taxa) (l : List Net) : Prop := X = ∅ ∧ l = []

def Correct (E : Edges) (X : Taxa) (c : Counts) : Prop :=
  Counted (networkAt E X) c.ordinary ∧ Counted (forestAt E X) c.forest ∧
    Counted (sideAt E X) c.side

end BinetCounts
