module
public import SparseSplits.Model
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SparseSplits
open Finset Filter
open scoped Classical

def charge {ι : Type} [Fintype ι] {n m : ℕ} (π : Groups n m ι) (X : Alignment n m)
    (j : Fin m) (s : Split n) : Finset ι :=
  univ.filter fun a => ∃ i, π j i = a ∧ X j i ≠ none ∧ X j i ≠ some (s i)

def extendSets {ι : Type} [Fintype ι] {n m : ℕ} (N : Candidate n) (π : Groups n m ι)
    (X : Alignment n m) (j : Fin m) (D : Finset (Finset ι)) : Finset (Finset ι) :=
  D.biUnion fun d => (univ.filter N.2.displays).image fun s => d ∪ charge π X j s

def minimal {ι : Type} (A : Finset (Finset ι)) : Finset (Finset ι) :=
  A.filter fun s => ∀ t ∈ A, ¬ t ⊂ s

def search {ι : Type} [Fintype ι] {n m : ℕ} (N : Candidate n) (π : Groups n m ι)
    (X : Alignment n m) (js : List (Fin m)) : Finset (Finset ι) :=
  js.foldl (fun D j => minimal (extendSets N π X j D)) {∅}

end SparseSplits
