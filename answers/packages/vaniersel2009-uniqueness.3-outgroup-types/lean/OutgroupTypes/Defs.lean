module

public import Mathlib

@[expose] public section

namespace OutgroupTypes

def Compatible {α ι : Type*} (w : Finset α → α → ℕ) (classOf : α → ι) : Prop :=
  ∀ p : Finset α, p.card = 2 → ∀ c d : α, c ∉ p → d ∉ p →
    classOf c = classOf d → w p c = w p d

def profile {α ι : Type*} [DecidableEq ι] (classOf : α → ι) (s : Finset α) (i : ι) : ℕ :=
  (s.filter (fun c => classOf c = i)).card

def crossing {α : Type*} (w : Finset α → α → ℕ) (a b : Finset α) : ℕ :=
  ∑ p ∈ a.powersetCard 2, ∑ c ∈ b, w p c

def pairSum {α ι : Type*} (coefficient : Finset α → ι → ℕ) (a : Finset α) (i : ι) : ℕ :=
  ∑ p ∈ a.powersetCard 2, coefficient p i

def zeta {α R : Type*} [AddCommMonoid R] (f : Finset α → R) (s : Finset α) : R :=
  ∑ a ∈ s.powerset, f a

def coverProduct {α R : Type*} [DecidableEq α] [Semiring R]
    (f g : Finset α → R) (s : Finset α) : R :=
  ∑ ab ∈ (s.powerset ×ˢ s.powerset).filter (fun ab => ab.1 ∪ ab.2 = s),
    f ab.1 * g ab.2

end OutgroupTypes
