module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push

@[expose] public section

namespace RankedForests

abbrev Poly := List (List ℕ × ℚ)

def coeff (p : Poly) (m : List ℕ) : ℚ :=
  (p.map fun t => if t.1 = m then t.2 else 0).sum

def support (p : Poly) : Finset (List ℕ) :=
  (p.map Prod.fst).toFinset

noncomputable def monomial (m : List ℕ) (x : ℕ → ℝ) : ℝ :=
  (m.map x).prod

noncomputable def peval (p : Poly) (x : ℕ → ℝ) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * monomial t.1 x).sum

def samePoly (p q : Poly) : Prop :=
  ∀ m ∈ support p ∪ support q, coeff p m = coeff q m

instance (p q : Poly) : Decidable (samePoly p q) := by
  unfold samePoly
  infer_instance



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


/-- Representatives of the ranked binary shapes on five labels. -/
def canonical : List Ranking :=
  [leftTree, [24, 6, 25, 31], [24, 6, 30, 31], [24, 28, 3, 31], [24, 28, 30, 31]]

end RankedForests

namespace RankedForests

/-- Exchange two adjacent taxon bits. -/
def exchange (i : Fin 4) (a : ℕ) : ℕ :=
  if a.testBit i.val = a.testBit (i.val + 1) then a else a ^^^ (3 <<< i.val)

def swapLabels (i : Fin 4) (s : Ranking) : Ranking := s.map (exchange i)

def relabel (w : List (Fin 4)) (s : Ranking) : Ranking :=
  w.foldl (fun t i => swapLabels i t) s

def equivalent (s t : Ranking) : Prop :=
  ∃ w, relabel w s = leftTree ∧ relabel w t = rightTree

end RankedForests

namespace RankedForests

noncomputable def curvature (z : ℝ) : ℝ := 10*z^4 + 25*z^2 + 10*z - 45

noncomputable def slope (y z : ℝ) : ℝ :=
  y^2 * curvature z - 50*y*z^2 - 30*z + 90

noncomputable def thresholdNumerator (y z : ℝ) : ℝ :=
  180 - 120*z + y * (10*z^3 + 60*z - 120)

noncomputable def boundary (z : ℝ) : ℝ := (z - 1)^2 * (2*z^2 + 2*z - 3) / 36

end RankedForests

open scoped BigOperators
open RankedForests
noncomputable section
namespace RankedForestsChallenge

set_option linter.unusedSectionVars false
set_option warningAsError false

section

theorem peval_group (p : Poly) (s : Finset (List ℕ)) (x : ℕ → ℝ)
    (hs : ∀ t ∈ p, t.1 ∈ s) :
    peval p x = s.sum (fun m => (coeff p m : ℝ) * monomial m x) := by
  sorry

theorem samePoly_sound {p q : Poly} (h : samePoly p q) (x : ℕ → ℝ) :
    peval p x = peval q x := by
  sorry

theorem peval_append (p q : Poly) (x : ℕ → ℝ) :
    peval (p ++ q) x = peval p x + peval q x := by
  sorry

theorem peval_scale (c : ℚ) (p : Poly) (x : ℕ → ℝ) :
    peval (pscale c p) x = (c : ℝ) * peval p x := by
  sorry

theorem peval_difference (p q : Poly) (x : ℕ → ℝ) :
    peval (pdifference p q) x = peval p x - peval q x := by
  sorry

theorem small_certificates : ∀ n : Fin 5,
    ∀ s ∈ rankings n, ∀ g ∈ rankings n,
      smallCertificate (pdifference (rankedPolynomial n s s) (rankedPolynomial n s g)) := by
  sorry

theorem certificate_nonneg (p : Poly) (hp : smallCertificate p) (x : ℕ → ℝ)
    (h₀ : 0 ≤ x 0 ∧ x 0 ≤ 1) (h₁ : 0 ≤ x 1 ∧ x 1 ≤ 1) :
    0 ≤ peval p x := by
  sorry

theorem small_dominance (n : ℕ) (hn : n < 5) (s g : Ranking)
    (hs : s ∈ rankings n) (hg : g ∈ rankings n)
    (x : ℕ → ℝ) (hx : ValidParameters n x) :
    probability n s g x ≤ probability n s s x := by
  sorry

theorem five_polynomials :
    samePoly (rankedPolynomial 5 leftTree leftTree) selfPoly ∧
    samePoly (rankedPolynomial 5 leftTree rightTree) crossPoly ∧
    samePoly (rankedPolynomial 5 rightTree rightTree) selfPoly ∧
    samePoly (rankedPolynomial 5 rightTree leftTree) crossPoly := by
  sorry

theorem pair_region (x y : ℕ → ℝ)
    (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 leftTree rightTree x y ↔ 0 < margin x ∧ 0 < margin y := by
  sorry

theorem witness_parameters : ValidParameters 5 witnessParameters := by
  sorry

theorem witness_values :
    probability 5 leftTree leftTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 leftTree rightTree witnessParameters =
      941691802563 / 100000000000000 ∧
    probability 5 rightTree rightTree witnessParameters =
      468682306229 / 50000000000000 ∧
    probability 5 rightTree leftTree witnessParameters =
      941691802563 / 100000000000000 := by
  sorry

theorem five_wicked : WickedPair 5 leftTree rightTree
    witnessParameters witnessParameters := by
  sorry

theorem minimum_taxa :
    IsLeast {n : ℕ | ∃ s t x y, WickedPair n s t x y} 5 := by
  sorry

theorem exchange_below :
    ∀ i : Fin 4, ∀ a b : Fin 32, below (exchange i a) (exchange i b) = below a b := by
  sorry

theorem masks_bounded : ∀ s ∈ rankings 5, (∀ m ∈ s, m < 32) ∧
    ∀ j : Fin 5, ∀ m ∈ lineages 5 s j, m < 32 := by
  sorry

theorem swap_rankings : ∀ i : Fin 4, ∀ s ∈ rankings 5,
    swapLabels i s ∈ rankings 5 ∧ swapLabels i (swapLabels i s) = s := by
  sorry

theorem lineage_permutation : ∀ i : Fin 4, ∀ s ∈ rankings 5, ∀ j : Fin 5,
    (lineages 5 (swapLabels i s) j).Perm ((lineages 5 s j).map (exchange i)) := by
  sorry

theorem exchange_state (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    stateOK 5 (swapLabels i s) (swapLabels i g) e j = stateOK 5 s g e j := by
  sorry

theorem exchange_allowed (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    allowed 5 (swapLabels i s) (swapLabels i g) e j = allowed 5 s g e j := by
  sorry

theorem exchange_rate (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j : ℕ) (he : e < 3) (hj : j < 5) :
    rate 5 (swapLabels i s) (swapLabels i g) e j = rate 5 s g e j := by
  sorry

theorem exchange_transfer (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) (e j k : ℕ)
    (he : e < 3) (hj : j ≤ k) (hk : k < 5) :
    transfer 5 (swapLabels i s) (swapLabels i g) e j k = transfer 5 s g e j k := by
  sorry

theorem exchange_polynomial (i : Fin 4) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) :
    rankedPolynomial 5 (swapLabels i s) (swapLabels i g) = rankedPolynomial 5 s g := by
  sorry

theorem swap_injective (i : Fin 4) (s t : Ranking)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) (h : swapLabels i s = swapLabels i t) :
    s = t := by
  sorry

theorem relabel_mem (w : List (Fin 4)) (s : Ranking) (hs : s ∈ rankings 5) :
    relabel w s ∈ rankings 5 := by
  sorry

theorem relabel_injective (w : List (Fin 4)) (s t : Ranking)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) (h : relabel w s = relabel w t) :
    s = t := by
  sorry

theorem relabel_polynomial (w : List (Fin 4)) (s g : Ranking)
    (hs : s ∈ rankings 5) (hg : g ∈ rankings 5) :
    rankedPolynomial 5 (relabel w s) (relabel w g) = rankedPolynomial 5 s g := by
  sorry

theorem relabel_wicked (w : List (Fin 4)) (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5) :
    WickedPair 5 (relabel w s) (relabel w t) x y ↔ WickedPair 5 s t x y := by
  sorry

theorem normalize_rank (s : Ranking) (hs : s ∈ rankings 5) :
    ∃ w : List (Fin 4), relabel w s ∈ canonical := by
  sorry

theorem canonical_pair (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ canonical) (h : WickedPair 5 s t x y) : s = leftTree ∧ t = rightTree := by
  sorry

theorem canonical_iff (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ canonical) (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 s t x y ↔ s = leftTree ∧ t = rightTree ∧ 0 < margin x ∧ 0 < margin y := by
  sorry

theorem partner_unique (s t u : Ranking) (x y z : ℕ → ℝ)
    (hs : s ∈ canonical) (ht : WickedPair 5 s t x y) (hu : WickedPair 5 s u x z) :
    t = u := by
  sorry

theorem five_pair_criterion (s t : Ranking) (x y : ℕ → ℝ)
    (hs : s ∈ rankings 5) (ht : t ∈ rankings 5)
    (hx : ValidParameters 5 x) (hy : ValidParameters 5 y) :
    WickedPair 5 s t x y ↔ equivalent s t ∧ 0 < margin x ∧ 0 < margin y := by
  sorry

theorem unique_partner (s t u : Ranking) (x y z : ℕ → ℝ)
    (ht : WickedPair 5 s t x y) (hu : WickedPair 5 s u x z) : t = u := by
  sorry

theorem forest_bound (W : Finset Ranking) (x : Ranking → ℕ → ℝ)
    (hw : ∀ s ∈ W, ∀ t ∈ W, s ≠ t → WickedPair 5 s t (x s) (x t)) :
    W.card ≤ 2 := by
  sorry

theorem forest_attains :
    ∃ W : Finset Ranking, W.card = 2 ∧ ∀ s ∈ W, ∀ t ∈ W, s ≠ t →
      WickedPair 5 s t witnessParameters witnessParameters := by
  sorry

theorem collapsed_margin (z : ℝ) :
    margin (fun e => if e = 2 then z else 1) =
      (z-1)^2 * (2*z^2 + 2*z - 3) / 36 := by
  sorry

theorem linear_margin (x : ℕ → ℝ) :
    180 * margin x = x 0 * slope (x 1) (x 2) - thresholdNumerator (x 1) (x 2) := by
  sorry

theorem slope_bounds (y z : ℝ) (hy : 0 < y) (hy' : y < 1)
    (hz : 0 < z) (hz' : z < 1) :
    0 < slope y z ∧ slope y z ≤ 90 := by
  sorry

theorem earliest_interval (x : ℕ → ℝ) (hx : ValidParameters 5 x) :
    0 < margin x ↔ thresholdNumerator (x 1) (x 2) / slope (x 1) (x 2) < x 0 := by
  sorry

theorem boundary_loss (x : ℕ → ℝ) :
    180 * (boundary (x 2) - margin x) =
      (1 - x 0) * slope (x 1) (x 2) + (1 - x 1) *
       ((1 + x 1) * curvature (x 2) - 50*(x 2)^2 - 10*(x 2)^3 - 60*(x 2) + 120) := by
  sorry

theorem terminal_necessary (x : ℕ → ℝ) (hx : ValidParameters 5 x) (h : 0 < margin x) :
    0 < 2*(x 2)^2 + 2*x 2 - 3 := by
  sorry

theorem terminal_sufficient (z : ℝ) (hz : 0 < z) (hz' : z < 1)
    (h : 0 < 2*z^2 + 2*z - 3) :
    ∃ x : ℕ → ℝ, ValidParameters 5 x ∧ x 2 = z ∧ 0 < margin x := by
  sorry

theorem terminal_projection (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
    (∃ x, ValidParameters 5 x ∧ x 2 = z ∧ WickedPair 5 leftTree rightTree x x) ↔
       0 < 2*z^2 + 2*z - 3 := by
  sorry

end

end RankedForestsChallenge
