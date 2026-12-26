module
public import FixedTaxonLikelihood.PruningDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihood

def pooledReal {n : ℕ} (r : ℕ) (k : Fin n → Fin n) (v : Option (Fin n) → ℝ) : ℝ :=
  let A := univ.image k
  (∑ i ∈ A, v (some i)) + (↑(r - A.card) : ℝ) * v none

def messageGates {n d : ℕ} (r : ℕ) (x : Parameters d) (k : Fin n → Fin n) :
    Plan d n → (Option (Fin n) → ℝ) → Prop
  | .tip e i, v => ∀ a, v a = (1 - x e) * (1 / (r : ℝ)) + if a = some (k i) then x e else 0
  | .edge e T, v => ∃ w z, messageGates r x k T w ∧ z = pooledReal r k w ∧
      ∀ a, v a = (1 - x e) * (1 / (r : ℝ)) * z + x e * w a
  | .fork T U, v => ∃ w u, messageGates r x k T w ∧ messageGates r x k U u ∧
      ∀ a, v a = w a * u a

def powerGates (x : ℝ) : List Bool → ℝ → Prop
  | [], y => y = 1
  | b :: bs, y => ∃ z w, powerGates x bs z ∧ w = z*z ∧ y = if b then w*x else w

def productGates : List ℝ → ℝ → Prop
  | [], y => y = 1
  | a :: as, y => ∃ z, productGates as z ∧ y = a*z

def likelihoodGates {n d r m : ℕ} (T : Plan d n) (data : Fin m → Fin n → Fin r)
    (c : Counts m) (x : Parameters d) (y : ℝ) : Prop :=
  ∃ v : Fin m → ℝ, productGates (List.ofFn v) y ∧
    ∀ i, ∃ w z, messageGates r x (patternKey (data i)) T w ∧
      z = (1 / (r:ℝ)) * pooledReal r (patternKey (data i)) w ∧
      powerGates z (c i).bits (v i)

end FixedTaxonLikelihood
