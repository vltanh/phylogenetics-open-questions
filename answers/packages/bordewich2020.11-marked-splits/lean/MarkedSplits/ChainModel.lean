module

public import MarkedSplits.Model

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace MarkedSplits

structure Tips where
  X : Finset ℕ
  E : Fin 4 → Finset Arc
  p : Fin 4 → ℕ → V

structure CherryFree (T : Tips) : Prop where
  parent : ∀ i x, x ∈ T.X → (T.p i x,.inl x) ∈ T.E i
  sink : ∀ i x, x ∈ T.X → ∀ v, (.inl x,v) ∉ T.E i
  rooted : ∀ i, thin (T.E i)
  binary : ∀ i v, (post (T.E i) v).card ≤ 2
  order : ∀ i, ∃ t : V → ℕ, ∀ e ∈ T.E i, t e.1 < t e.2
  free : ∀ x ∈ T.X, ∀ y ∈ T.X, (∀ i, T.p i x = T.p i y) → x = y

def nextTaxon (T : Tips) (x y : ℕ) : Prop := x ∈ T.X ∧ y ∈ T.X ∧
  ∀ i, (T.p i x,T.p i y) ∈ T.E i

def onChain (T : Tips) (x : ℕ) : Prop := ∃ y, nextTaxon T x y ∨ nextTaxon T y x

structure SideData where
  X : Finset ℕ
  sides : Finset ℕ
  side : ℕ → ℕ
  group : ℕ → ℕ
  last : Finset ℕ

structure SideRules (D : SideData) : Prop where
  defined : ∀ x ∈ D.X, D.side x ∈ D.sides
  bottom : ∀ x ∈ D.X, ∀ y ∈ D.X, D.side x = D.side y → x ∈ D.last → y ∈ D.last → x = y
  upper : ∀ x ∈ D.X, ∀ y ∈ D.X, D.side x = D.side y → x ∉ D.last → y ∉ D.last →
    D.group x = D.group y

def removal (D : SideData) (R : Finset ℕ) : Prop :=
  R ⊆ D.X ∧ ∀ x ∈ R, ∀ y ∈ R, x ∉ D.last → y ∉ D.last → D.group x = D.group y → x = y

end MarkedSplits
