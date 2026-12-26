module
public import FixedTaxonLikelihood.Defs

@[expose] public noncomputable section

open scoped BigOperators Topology
open FixedTaxonLikelihood Finset MvPolynomial Filter

namespace FixedTaxonLikelihood

/-- A tip includes its edge. A fork multiplies child messages at a common parent. -/
inductive Plan (d n : ℕ) where
  | tip (e : Fin d) (i : Fin n)
  | edge (e : Fin d) (T : Plan d n)
  | fork (T U : Plan d n)

def edges {d n : ℕ} : Plan d n → ℕ
  | .tip _ _ => 1
  | .edge _ T => edges T + 1
  | .fork T U => edges T + edges U

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ

def channel {d r : ℕ} (e : Fin d) (a b : Fin r) : Poly d :=
  (1 - X e) * C (1 / (r : ℚ)) + if a = b then X e else 0

def pruning {d n r : ℕ} (s : Fin n → Fin r) : Plan d n → Fin r → Poly d
  | .tip e i, a => channel e a (s i)
  | .edge e T, a => ∑ b, channel e a b * pruning s T b
  | .fork T U, a => pruning s T a * pruning s U a

def site {d n r : ℕ} (T : Plan d n) (s : Fin n → Fin r) : Poly d :=
  C (1 / (r : ℚ)) * ∑ a, pruning s T a

def patternKey {n r : ℕ} (s : Fin n → Fin r) (i : Fin n) : Fin n :=
  (univ.filter fun j => s j = s i).min' ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩

def pooled {n d : ℕ} (r : ℕ) (k : Fin n → Fin n) (v : Option (Fin n) → Poly d) : Poly d :=
  let A := univ.image k
  (∑ i ∈ A, v (some i)) + (↑(r - A.card) : Poly d) * v none

def packed {n d : ℕ} (r : ℕ) (k : Fin n → Fin n) : Plan d n → Option (Fin n) → Poly d
  | .tip e i, a => (1 - X e) * C (1 / (r : ℚ)) + if a = some (k i) then X e else 0
  | .edge e T, a => (1 - X e) * C (1 / (r : ℚ)) * pooled r k (packed r k T) + X e * packed r k T a
  | .fork T U, a => packed r k T a * packed r k U a

def packedSite {n d : ℕ} (r : ℕ) (T : Plan d n) (k : Fin n → Fin n) : Poly d :=
  C (1 / (r : ℚ)) * pooled r k (packed r k T)

def tally {n m r : ℕ} (data : Fin m → Fin n → Fin r) (c : Counts m)
    (k : Fin n → Fin n) : ℕ :=
  ∑ i ∈ univ.filter (fun i => patternKey (data i) = k), c i

end FixedTaxonLikelihood
