module

public import InversionMoments.EditDefs
public import InversionMoments.GaugeDefs

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset

def near {n : ℕ} (L : ℕ) (a b : Fin n) : Prop :=
  (a-b).val < L ∨ (b-a).val < L

noncomputable def crowded {n m : ℕ} (L : ℕ) (x : Fin m → Fin n) : Finset (Fin m) :=
  univ.filter fun i => ∃ j, i ≠ j ∧ near L (x i) (x j)

def starts {n L : ℕ} (h : History n L) (i : Fin h.length) : Fin n := (h.get i).1

def joins {n L : ℕ} (X Y : Order n) (g : History n L) : Prop :=
  ∃ (s t : ℕ) (b c : Bool), applyHistory (reading s b X) g = reading t c Y

def orbitBest {n L : ℕ} (eta : Fin L → ℝ) (X Y : Order n) (d : ℝ) : Prop :=
  (∃ g : History n L, permitted eta g ∧ joins X Y g ∧ editCost eta g = d) ∧
  ∀ g : History n L, permitted eta g → joins X Y g → d ≤ editCost eta g

noncomputable def crowdMean (n L m : ℕ) :=
  (∑ x : Fin m → Fin n, ((crowded L x).card : ℝ)) / (n : ℝ)^m

end InversionMoments
