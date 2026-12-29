module

public import ThinBinets.Types
public import ThinBinets.SampleData
public import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

inductive Tree3 (X : Type) where
  | leaf
  | node (side : X → Fin 3) (a b c : Tree3 X)

variable {X M J : Type}

def Tree3.triangle : Tree3 X → Plan X
  | .leaf => .tips
  | .node s a b c =>
      .split true (fun x => decide (s x ≠ 2))
        (.split false (fun x => decide (s x = 0)) a.triangle b.triangle) c.triangle

def Tree3.cousin : Tree3 X → X → X → X → Prop
  | .leaf, _,_,_ => False
  | .node s a b c, x,y,z =>
      (s x = 0 ∧ s y = 1 ∧ s z = 2) ∨
      (s x = 0 ∧ s y = 0 ∧ s z = 0 ∧ a.cousin x y z) ∨
      (s x = 1 ∧ s y = 1 ∧ s z = 1 ∧ b.cousin x y z) ∨
      (s x = 2 ∧ s y = 2 ∧ s z = 2 ∧ c.cousin x y z)

def hit (c d : Fin 3) : ℝ := if c = d then 1 else 0

def query (l : X → X → Fin 3) (x y z : X) :=
  (hit (l x y) 0 + hit (l x z) 1 + hit (l y z) 1) / 3

variable [Fintype M] [Fintype J]

structure Law (X : Type) [Fintype X] where
  wt : X → ℝ
  pos : ∀ x, 0 ≤ wt x
  one : ∑ x, wt x = 1

def Law.mean {A : Type} [Fintype A] (p : Law A) (h : A → ℝ) := ∑ a, p.wt a * h a

structure Probe (M : Type) [Fintype M] where
  law : Law (M × M × M)
  first : M
  distinct : ∀ x y z, 0 < law.wt (x,y,z) → x ≠ y ∧ x ≠ z ∧ y ≠ z

def Probe.avg (p : Probe M) (h : M → M → M → ℝ) :=
  p.law.mean (fun t => h t.1 t.2.1 t.2.2)

def iid {C : Type} [Fintype C] (d : Law C) (h : C → C → C → ℝ) :=
  d.mean fun x => d.mean fun y => d.mean fun z => h x y z

def Probe.Mixes (p : Probe M) (k : ℕ) :=
  ∀ (h : Board k → Board k → Board k → ℝ),
    (∀ x y z, 0 ≤ h x y z ∧ h x y z ≤ 1) →
    ∀ b : ℝ, (∀ d : Law (Board k), iid d h ≤ b) →
    ∀ a : M → Board k, p.avg (fun x y z => h (a x) (a y) (a z)) ≤ b + 1 / (k:ℝ)

def Probe.test (p : Probe M) (a : M → X) (t : Plan X) :=
  p.avg fun x y z => query t.call (a x) (a y) (a z)

def Probe.ties (p : Probe M) (k : ℕ) (f : M → ℕ) :=
  p.avg fun x y z => (collision k f x y + collision k f x z + collision k f y z) / 3

def Probe.pattern (p : Probe M) (a : M → X) (t : Tree3 X) :=
  ∀ x y z, 0 < p.law.wt (x,y,z) → t.cousin (a x) (a y) (a z)

structure Batch (M X J : Type) [Fintype J] where
  law : Law J
  tuple : J → M → X
  inj : ∀ j, Injective (tuple j)

def Batch.value (B : Batch M X J) (p : Probe M) (t : Plan X) :=
  B.law.mean fun j => p.test (B.tuple j) t

def leads (f : M → ℕ) (x : M) := ∀ y, f x ≤ f y

def Probe.envelope (p : Probe M) (k : ℕ) (f : M → ℕ) :=
  (if leads f p.first then 1 else 0) + p.ties k f / 2

def Batch.payoff (B : Batch M X J) (p : Probe M) (k : ℕ) (f : X → ℕ) (t : Tree3 X) :=
  B.law.mean fun j => if p.pattern (B.tuple j) t ∧ leads (f ∘ B.tuple j) p.first then 1 else p.ties k (f ∘ B.tuple j) / 2

def classify {k : ℕ} (x y : Board k) : Fin 3 :=
  comparePair x.1.val y.1.val x.2.val y.2.val

end
end ThinBinets
