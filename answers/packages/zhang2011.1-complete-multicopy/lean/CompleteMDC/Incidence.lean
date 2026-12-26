module
public import CompleteMDC.Counts
@[expose] public noncomputable section
namespace CompleteMDC
open Finset Real Filter Topology
open scoped Classical

variable {A : Type}

def onClades (f : Tree A → Prop) : Tree A → Prop
  | .leaf _ => True
  | .fork l r => f l ∧ f r ∧ onClades f l ∧ onClades f r

def frequencies (n : ℝ) (p : Tree A → ℕ) (v : Tree A → ℝ)
    (J : Type) [Fintype J] (t : Tree A) : Prop :=
  ∃ (a b : ℕ) (r y : J → ℝ),
    let L := (a:ℝ)*(a-1)/(n*(n-1))
    let R := (b:ℝ)*(b-1)/(n*(n-1))
    let x := ((a:ℝ)+b)/(2*n)
    let m := n/2
    size t = a+b ∧ p t = a*b ∧
    (∑ i, r i)/Fintype.card J = m*(L*R) ∧
    v t = m*((L+R)/2) + m*((L*(b/n)+R*(a/n))/2) +
      (∑ i, r i)/Fintype.card J + (∑ i, y i)/Fintype.card J ∧
    (∀ i, 0 ≤ r i) ∧ (∀ i, r i/m ≤ x) ∧ (∀ i, 0 ≤ y i) ∧
    ∀ i, y i ≤ 4*(r i/m) + (∏ j ∈ range 5, max (r i-j) 0/(m-j))*(r i/2)

end CompleteMDC
