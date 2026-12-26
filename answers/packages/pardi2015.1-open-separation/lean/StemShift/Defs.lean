module
public import Mathlib
@[expose] public noncomputable section
namespace StemShift
open Finset
open scoped Classical

structure Block (K : Type) where
  src : Finset ℝ
  tgt : Finset ℝ
  send : ℝ → ℝ
  left : K → Set ℝ
  right : K → Set ℝ
  lands : ∀ a ∈ src, send a ∈ tgt
  sign : ∀ k x, x ∈ left k → 0 ≤ x
  order : ∀ a ∈ src, send a ≤ a
  marker : ∃ k, 0 ∈ right k
  transfer : ∀ k b, b ∈ tgt → ∀ y,
    y ∈ right k ↔ ∃ a ∈ src, send a = b ∧ ∃ x ∈ left k, a + x = b + y

def shifts {K : Type} (B : Block K) (b : ℝ) :=
  (B.src.filter fun a => B.send a = b).image (fun a => a-b)

def adds (D : Finset ℝ) (s t : Set ℝ) : Prop :=
  ∀ y, y ∈ t ↔ ∃ d ∈ D, ∃ x ∈ s, y = d+x

def uniformShift {K : Type} (t : K → Set ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ k, 0 ∈ t k → d ∈ t k

def offset (s : Set ℝ) (D : Finset ℝ) (y : ℝ) : Prop :=
  ∃ d ∈ D, y-d ∈ s

def core (s : Set ℝ) (D : Finset ℝ) : Set ℝ :=
  {x | ∀ d ∈ D, d+x ∈ s}

def connects {V : Type} (s : Set V) (r : V → V → Prop) : Prop :=
  ∀ C : V → Prop, (∀ x y, r x y → (C x ↔ C y)) →
    ∀ a ∈ s, ∀ b ∈ s, C a ↔ C b

def signed {I : Type} (v : I → ℝ) (a b : Finset I) := ∑ i ∈ a, v i - ∑ i ∈ b, v i

end StemShift
