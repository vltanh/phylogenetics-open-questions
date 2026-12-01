import Mathlib

/-! Definitions for cut-rate certificates and a literal finite ranked-MSC model.
No theorem about an unformalized stochastic process is assumed here. -/
namespace CutAnomaly
open scoped BigOperators ENNReal

def indicator {ι : Type*} (pick : ι → Bool) (i : ι) : ℝ :=
  if pick i then 1 else 0

noncomputable def pairRate (c : ℝ) : ℝ := c * (c - 1) / 2

noncomputable def weightedHazard {ι : Type*} [Fintype ι]
    (q t : ι → ℝ) : ℝ := ∑ i, q i * t i

noncomputable def pathDensity {ι : Type*} [Fintype ι]
    (valid : Prop) (q t : ι → ℝ) : ℝ≥0∞ := by
  classical
  exact if valid then ENNReal.ofReal (Real.exp (-weightedHazard q t)) else 0

noncomputable def shortLength (ε : ℝ) : ℝ := -Real.log (1 - ε)
noncomputable def longLength (e Δ : ℝ) : ℝ := -e * Real.log (Δ / (8 * e))

abbrev Ranking := List ℕ

def below (a b : ℕ) : Bool := (a &&& b) == a

def leaves (n : ℕ) : List ℕ := (List.range n).map (fun i => 2 ^ i)

def merge (xs : List ℕ) (c : ℕ) : List ℕ :=
  c :: xs.filter (fun a => !(below a c))

def lineages (n : ℕ) (r : Ranking) (k : ℕ) : List ℕ :=
  (r.take k).foldl merge (leaves n)

def pairs (xs : List ℕ) : List (ℕ × ℕ) :=
  xs.flatMap (fun a => (xs.filter (fun b => a < b)).map (fun b => (a,b)))

def histories : ℕ → List ℕ → List Ranking
  | 0, _ => [[]]
  | k + 1, xs => (pairs xs).flatMap fun ab =>
      let c := ab.1 ||| ab.2
      (histories k (merge xs c)).map (fun r => c :: r)

def rankings (n : ℕ) : List Ranking :=
  if n = 0 then [] else histories (n-1) (leaves n)

def populations (n : ℕ) (s : Ranking) (e : ℕ) : List ℕ :=
  lineages n s (e+1)

def stateOK (n : ℕ) (s g : Ranking) (e j : ℕ) : Bool :=
  (lineages n g j).all (fun a => (populations n s e).any (below a))

def rate (n : ℕ) (s g : Ranking) (e j : ℕ) : ℕ :=
  ((populations n s e).map fun b =>
    ((lineages n g j).filter (fun a => below a b)).length.choose 2).sum

def allowed (n : ℕ) (s g : Ranking) (e j : ℕ) : Bool :=
  stateOK n s g e j && decide (j < g.length) &&
    (populations n s e).any (below (g[j]?.getD 0))

def transferQ (n : ℕ) (s g : Ranking) (e j k : ℕ) (x : ℚ) : ℚ :=
  if j ≤ k ∧ stateOK n s g e j = true ∧
      ((List.range (k-j)).map (· + j)).all (allowed n s g e) = true then
    let qs := ((List.range (k-j+1)).map (· + j)).map (rate n s g e)
    (qs.map fun q => x ^ q / ((qs.filter (· != q)).foldl
        (fun a r => a * ((r : ℚ) - (q : ℚ))) 1)).sum
  else 0

def rootWeightQ (n j : ℕ) : ℚ :=
  ((((List.range (n-j-1)).map (· + 2)).map fun k =>
    (k.choose 2 : ℚ)).prod)⁻¹

def probabilityQ (n : ℕ) (s g : Ranking) (x : ℕ → ℚ) : ℚ :=
  let initial := (List.range n).map (fun j => if j = 0 then (1 : ℚ) else 0)
  let final := (List.range (n-2)).foldl (fun ps e =>
    (List.range n).map fun k =>
      ((List.range (k+1)).map fun j =>
        (ps[j]?.getD 0) * transferQ n s g e j k (x e)).sum) initial
  ((List.range n).map fun j => rootWeightQ n j * (final[j]?.getD 0)).sum

/-- Literal matching-lineage counts in each ancestral population cut. -/
def cutWord (n : ℕ) (s : Ranking) (e : ℕ) : List ℕ :=
  (List.range e).map fun j =>
    let p := ((lineages n s e).find? (below (s[j]?.getD 0))).getD 0
    ((lineages n s j).filter (fun a => below a p)).length - 1

def descending : List ℕ → Bool
  | a :: b :: rest => decide (b ≤ a) && descending (b :: rest)
  | _ => true

def cutPass (n : ℕ) (s : Ranking) : Bool :=
  ((List.range (n-2)).map fun e => descending (cutWord n s (e+1))).all id

/-- The older sibling-population MP condition, for comparison only. -/
def localWord (n : ℕ) (s : Ranking) (j : ℕ) : List ℕ :=
  let c := s[j]?.getD 0
  let children := (lineages n s j).filter (fun a => below a c)
  ((List.range j).filter (fun k => below (s[k]?.getD 0) c)).map fun k =>
    let p := (children.find? (below (s[k]?.getD 0))).getD 0
    ((lineages n s k).filter (fun a => below a p)).length - 1

def allLocalMP (n : ℕ) (s : Ranking) : Bool :=
  ((List.range (n-1)).map fun j => descending (localWord n s j)).all id

def sixSpecies : Ranking := [3,12,28,35,63]
def sixRival : Ranking := [12,3,28,35,63]
def sixParameters : ℕ → ℚ := fun e => if e = 2 then 1/100 else 999/1000

def recipeParameters : ℕ → ℚ :=
  fun e => if e = 2 then 1/5159780352 else 51839/51840

end CutAnomaly
