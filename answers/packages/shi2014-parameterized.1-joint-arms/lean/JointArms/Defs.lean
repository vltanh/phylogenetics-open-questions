module
public import Mathlib
@[expose] public noncomputable section
namespace JointArms
open Finset
open scoped Classical

variable {X I C G : Type}

structure Profile (X I : Type) where
  q : I → X → X → X → X → Prop
  r : I → X → X → X → Prop

def Uniform (p : I → Prop) := ∀ i j, p i ↔ p j

def Valid (T : Profile X I) (c : X → C) : Prop :=
  (∀ x y z w, x ≠ y → z ≠ w → c x = c y → c z = c w →
    Uniform (fun i => T.q i x y z w) ∧
    (c x ≠ c z → ∀ i, T.q i x y z w)) ∧
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z → c x = c y → c x = c z →
    Uniform (fun i => T.r i x y z)

def Away (a b x : X) := x ≠ a ∧ x ≠ b

def Alone (c : X → C) (a : X) := ∀ x, c x = c a → x = a

def Refines (c : X → C) (f : X → G) := ∀ x y, c x = c y → f x = f y

def keep (a b : X) (cell : X → G) (j : G) (x : X) : G :=
  if x = a ∨ x = b then j else cell x

structure PathData (T : Profile X I) (a b : X) (arm : X → I → G) where
  ne : a ≠ b
  first : I
  cherry : ∀ x y, Away a b x → Away a b y → x ≠ y → T.q first a b x y
  cross : ∀ x y, Away a b x → Away a b y → x ≠ y → ¬ T.q first a x b y
  classify : ∀ x y, Away a b x → Away a b y → x ≠ y →
    ∀ i, T.q i a b x y ↔ arm x i = arm y i

structure Planted (T : Profile X I) (a b : X) (arm : X → I → G) (top : I → G)
    extends PathData T a b arm where
  sister : ∀ x, Away a b x → T.r first a b x
  above : ∀ x, Away a b x → ∀ i, T.r i a b x ↔ arm x i = top i

def SameAfter (T : Profile X I) (a : X) (e : X ≃ X) : Prop :=
  (∀ x y z w, x ≠ a → y ≠ a → z ≠ a → w ≠ a → ∀ i,
    T.q i x y z w ↔ T.q i (e x) (e y) (e z) (e w)) ∧
  ∀ x y z, x ≠ a → y ≠ a → z ≠ a → ∀ i,
    T.r i x y z ↔ T.r i (e x) (e y) (e z)

def Crosses (c : X → C) (j : C) (e : X → Bool) :=
  ∃ x y, c x = j ∧ c y = j ∧ e x ≠ e y

def separate (c : X → C) (j : C) (e : X → Bool) (x : X) : C × Bool :=
  (c x, if c x = j then e x else false)

def order (s : Finset X) (c : X → C) := (s.image c).card

def witnesses (S : Set (Set X)) (x y z w : X) : Prop :=
  ∃ e ∈ S, x ∈ e ∧ y ∈ e ∧ z ∉ e ∧ w ∉ e

def profile (S : I → Set (Set X)) (oriented : Bool) : Profile X I where
  q i x y z w := witnesses (S i) x y z w ∨ witnesses (S i) z w x y
  r i x y z := oriented ∧ witnesses (S i) x y z z

def Short (S : Set (Set X)) (a b : X) : Prop :=
  ∀ e ∈ S, a ∈ e → b ∉ e →
    (e = {a} ∧ {b} ∈ S) ∨
    (e = {b}ᶜ ∧ {a}ᶜ ∈ S) ∨
    (e \ {a} ∈ S ∧ insert b e ∈ S)

def rate : ℝ := 1 + Real.sqrt 2

inductive Run {S : Type} (feasible : S → Prop) (r : ℝ) : S → ℕ → Prop → ℕ → Prop
  | leaf (s : S) (k : ℕ) (answer : Prop) (test : answer ↔ feasible s) :
    Run feasible r s k answer 1
  | fork (s : S) (k n : ℕ) (many : 2 ≤ n)
    (child : Fin n → S) (cost : Fin n → ℕ) (answer : Fin n → Prop) (nodes : Fin n → ℕ)
    (cover : feasible s ↔ ∃ i, feasible (child i)) (paid : ∀ i, 0 < cost i ∧ cost i ≤ k)
    (bound : ∑ i, (r⁻¹)^(cost i) ≤ 1)
    (go : ∀ i, Run feasible r (child i) (k-cost i) (answer i) (nodes i)) :
    Run feasible r s k (∃ i, answer i) (1 + ∑ i, nodes i)

end JointArms
