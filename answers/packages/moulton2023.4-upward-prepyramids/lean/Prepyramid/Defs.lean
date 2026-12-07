module
public import Mathlib
@[expose] public noncomputable section

namespace Prepyramid

abbrev Cluster (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Cluster n)
variable {n : ℕ}

def interval (n a b : ℕ) : Cluster n :=
  Finset.univ.filter fun x => a ≤ x.val+1 ∧ x.val+1 ≤ b
def base (n : ℕ) : Family n :=
  insert Finset.univ (Finset.univ.image fun x : Fin n => {x})
def ordered (f : Family n) : Prop :=
  0 < n ∧ base n ⊆ f ∧ ∀ a ∈ f, ∃ i j, 1 ≤ i ∧ i ≤ j ∧ j ≤ n ∧ a=interval n i j
def arc (f : Family n) (a b : Cluster n) : Prop :=
  a∈f ∧ b∈f ∧ b ⊂ a ∧ ¬ ∃ c ∈ f, b ⊂ c ∧ c ⊂ a
def adj (f : Family n) (a b : Cluster n) := arc f a b ∨ arc f b a

abbrev Point := ℝ × ℝ
structure Drawing (n : ℕ) where
  pos : Cluster n → Point
  curve : Cluster n → Cluster n → ℝ → Point

def Fits (f : Family n) (d : Drawing n) : Prop :=
  Set.InjOn d.pos (f : Set (Cluster n)) ∧
  (∀ a b, arc f a b → ContinuousOn (d.curve a b) (Set.Icc 0 1) ∧
    Set.InjOn (d.curve a b) (Set.Icc 0 1) ∧ d.curve a b 0 = d.pos a ∧ d.curve a b 1 = d.pos b) ∧
  (∀ a b, arc f a b → ∀ s ∈ Set.Ioo 0 1, ∀ c ∈ f, d.curve a b s ≠ d.pos c) ∧
  (∀ a b c e, arc f a b → arc f c e → (a,b) ≠ (c,e) →
    ∀ s ∈ Set.Ioo 0 1, ∀ t ∈ Set.Ioo 0 1, d.curve a b s ≠ d.curve c e t)
def Planar (f : Family n) := ∃ d, Fits f d
def Upward (f : Family n) := ∃ d, Fits f d ∧ ∀ a b, arc f a b →
  StrictMonoOn (fun s => (d.curve a b s).2) (Set.Icc 0 1)
def five : Family 5 :=
  base 5 ∪ {interval 5 1 4,interval 5 2 5,interval 5 2 3,interval 5 3 4}
def obstruction (f : Family 5) := five ⊆ f ∧ interval 5 2 4 ∉ f
def obstructionArcs : Finset (Cluster 5 × Cluster 5) :=
  let root := interval 5 1 5
  let a := interval 5 1 4
  let b := interval 5 2 5
  let c := interval 5 2 3
  let d := interval 5 3 4
  let sink := interval 5 3 3
  {(root,a), (root,b), (a,c), (a,d), (b,c), (b,d), (c,sink), (d,sink)}

def six : Family 6 := base 6 ∪ {interval 6 1 4,interval 6 2 5,interval 6 3 6}

def biclique (f : Family n) (p q : ℕ) : Prop :=
  ∃ l r : Family n, l ⊆ f ∧ r ⊆ f ∧ Disjoint l r ∧ l.card=p ∧ r.card=q ∧
    ∀ a ∈ l, ∀ b ∈ r, adj f a b
def bagsOK {m : ℕ} (f : Family n) (bg : Fin (m+1) → Family n) (w : ℕ) :=
  (∀ i, (bg i).card ≤ w+1 ∧ bg i ⊆ f) ∧ (∀ a ∈ f, ∃ i, a ∈ bg i) ∧
    ∀ a b, adj f a b → ∃ i, a ∈ bg i ∧ b ∈ bg i
def PathWidthLE (f : Family n) (w : ℕ) :=
  ∃ (m : ℕ) (bg : Fin (m+1) → Family n), bagsOK f bg w ∧
    ∀ a ∈ f, ∀ i j k, i ≤ j → j ≤ k → a ∈ bg i → a ∈ bg k → a ∈ bg j
def TreeWidthLE (f : Family n) (w : ℕ) :=
  ∃ (m : ℕ) (bg : Fin (m+1) → Family n) (g : SimpleGraph (Fin (m+1))), g.IsTree ∧ bagsOK f bg w ∧
    ∀ a ∈ f, (g.induce {i | a ∈ bg i}).Connected

end Prepyramid
