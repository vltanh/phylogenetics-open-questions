import RankedForests.PolynomialDefs

/-! Ranked tree probabilities are defined by the finite spectral formula for the
standard multispecies coalescent with one lineage per taxon and a common
coalescent clock. Ranks are ordered from youngest to oldest. -/
namespace RankedForests

abbrev Ranking := List ℕ
def pscale (c : ℚ) (p : Poly) : Poly :=
  p.map (fun a => (a.1, c * a.2))

def pmul (p q : Poly) : Poly :=
  p.flatMap (fun a => q.map (fun b => (a.1 ++ b.1, a.2 * b.2)))

def pdifference (p q : Poly) : Poly := p ++ pscale (-1) q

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

/-- Spectral transition along one prescribed ranked path. A monomial is the
list of its variable indices, repeated according to their exponents. -/
def transfer (n : ℕ) (s g : Ranking) (e j k : ℕ) : Poly :=
  if j ≤ k ∧ stateOK n s g e j = true ∧
      ((List.range (k-j)).map (· + j)).all (allowed n s g e) = true then
    let qs := ((List.range (k-j+1)).map (· + j)).map (rate n s g e)
    qs.map fun q =>
      (List.replicate q e, (((qs.filter (· != q)).foldl
        (fun a r => a * ((r : ℚ) - (q : ℚ))) 1)⁻¹))
  else []

def rootWeight (n j : ℕ) : ℚ :=
  ((((List.range (n-j-1)).map (· + 2)).map fun k =>
    (k.choose 2 : ℚ)).prod)⁻¹

def rankedPolynomial (n : ℕ) (s g : Ranking) : Poly :=
  let initial := (List.range n).map (fun j => if j = 0 then ([([],1)] : Poly) else [])
  let final := (List.range (n-2)).foldl (fun ps e =>
    (List.range n).map fun k =>
      ((List.range (k+1)).map fun j =>
        pmul (ps[j]?.getD []) (transfer n s g e j k)).flatten) initial
  ((List.range n).map fun j =>
    pscale (rootWeight n j) (final[j]?.getD [])).flatten

noncomputable def probability (n : ℕ) (s g : Ranking) (x : ℕ → ℝ) : ℝ :=
  peval (rankedPolynomial n s g) x

def ValidParameters (_n : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ e, 0 < x e ∧ x e < 1

def WickedPair (n : ℕ) (s t : Ranking) (x y : ℕ → ℝ) : Prop :=
  s ∈ rankings n ∧ t ∈ rankings n ∧ s ≠ t ∧
    ValidParameters n x ∧ ValidParameters n y ∧
    probability n s s x < probability n s t x ∧
    probability n t t y < probability n t s y

/-- The taxa are a,b,c,d,e with bits 1,2,4,8,16. -/
def leftTree : Ranking := [24,3,7,31]
def rightTree : Ranking := [3,24,28,31]
noncomputable def witnessParameters : ℕ → ℝ :=
  fun e => if e = 2 then 9/10 else 999/1000

/-- Exponents of the three interval variables in canonical order. -/
def m3 (a b c : ℕ) : List ℕ :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

/-- Explicit polynomials obtained from the finite ranked formula. -/
def selfPoly : Poly :=
  [(m3 1 2 4, -4/180), (m3 1 2 1, -20/180), (m3 1 2 0, 45/180),
   (m3 1 0 1, 60/180), (m3 1 0 0, -90/180), (m3 0 1 3, 10/180),
   (m3 0 1 1, 60/180), (m3 0 1 0, -120/180), (m3 0 0 1, -120/180),
   ([], 1)]

def crossPoly : Poly :=
  [(m3 1 2 4, 6/180), (m3 1 2 2, 25/180), (m3 1 2 1, -10/180),
   (m3 1 1 2, -50/180), (m3 1 0 1, 30/180)]

/-- Tensor Bernstein coefficients of bidegree (1,3), for small-order exclusions. -/
def smallCoefficient (p : Poly) (i j : ℕ) : ℚ :=
  (p.map fun a => a.2 * (i.choose (a.1.count 0) : ℚ) /
    ((1 : ℕ).choose (a.1.count 0) : ℚ) * (j.choose (a.1.count 1) : ℚ) /
    ((3 : ℕ).choose (a.1.count 1) : ℚ)).sum

def smallBasis (i j : ℕ) : Poly :=
  (List.range (1-i+1)).flatMap fun a =>
    (List.range (3-j+1)).map fun b =>
      (List.replicate (i+a) 0 ++ List.replicate (j+b) 1,
       (((1 : ℕ).choose i * (3 : ℕ).choose j * (1-i).choose a * (3-j).choose b : ℕ) : ℚ) *
         (-1 : ℚ)^(a+b))

def smallExpansion (p : Poly) : Poly :=
  pscale (smallCoefficient p 0 0) (smallBasis 0 0) ++
  pscale (smallCoefficient p 0 1) (smallBasis 0 1) ++
  pscale (smallCoefficient p 0 2) (smallBasis 0 2) ++
  pscale (smallCoefficient p 0 3) (smallBasis 0 3) ++
  pscale (smallCoefficient p 1 0) (smallBasis 1 0) ++
  pscale (smallCoefficient p 1 1) (smallBasis 1 1) ++
  pscale (smallCoefficient p 1 2) (smallBasis 1 2) ++
  pscale (smallCoefficient p 1 3) (smallBasis 1 3)

def smallCertificate (p : Poly) : Prop :=
  samePoly p (smallExpansion p) ∧ ∀ i : Fin 2, ∀ j : Fin 4,
    0 ≤ smallCoefficient p i j

instance (p : Poly) : Decidable (smallCertificate p) := by
  unfold smallCertificate
  infer_instance

noncomputable def margin (x : ℕ → ℝ) : ℝ := peval crossPoly x - peval selfPoly x

end RankedForests
