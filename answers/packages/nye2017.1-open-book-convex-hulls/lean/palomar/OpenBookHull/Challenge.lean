import Mathlib

noncomputable section

namespace OpenBookHullChallenge

-- BEGIN SHARED DEFINITIONS
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Chart (d : ℕ) := Vec d × ℝ

/-- The finite binary convex-combination closure of a set. -/
inductive Hull {E : Type*} [instAddCommGroupE : AddCommGroup E] [instModuleE : Module ℝ E]
    (S : Set E) : E → Prop
  | point {x : E} (hx : x ∈ S) : Hull S x
  | mix {x y : E} (hx : Hull S x) (hy : Hull S y)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      Hull S (a • x + b • y)

def cross {d : ℕ} (p q : Chart d) : Vec d :=
  fun i => (q.2 * p.1 i + p.2 * q.1 i) / (p.2 + q.2)

def lift {d : ℕ} (x : Vec d) : Chart d := (x, 0)

def Nonnegative {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Prop :=
  ∀ j p, p ∈ A j → 0 ≤ p.2

def spineSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | ∃ j, lift x ∈ A j} ∪
  {x | ∃ i j p q, i ≠ j ∧ p ∈ A i ∧ q ∈ A j ∧
    0 < p.2 ∧ 0 < q.2 ∧ x = cross p q}

def spineHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | Hull (spineSeeds A) x}

def pageSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := A j ∪ lift '' spineHull A

def pageHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := {p | Hull (pageSeeds A j) p}

def finitePageSeeds {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) := A j ∪ lift '' spineSeeds A

structure BookConvex {d : ℕ} {K : Type*} (Q : K → Set (Chart d)) : Prop where
  nonnegative : Nonnegative Q
  convex_page : ∀ j, Convex ℝ (Q j)
  spine : ∀ i j x, lift x ∈ Q i → lift x ∈ Q j
  crossing : ∀ i j p q, i ≠ j → p ∈ Q i → q ∈ Q j →
    0 < p.2 → 0 < q.2 → lift (cross p q) ∈ Q i

/-- The intersection of all geodesically convex page families containing A. -/
def bookHull {d : ℕ} {K : Type*} (A : K → Set (Chart d)) (j : K) :
    Set (Chart d) :=
  {p | ∀ Q : K → Set (Chart d), BookConvex Q → (∀ i, A i ⊆ Q i) → p ∈ Q j}

def projections {d : ℕ} {K : Type*} (A : K → Set (Chart d)) : Set (Vec d) :=
  {x | ∃ j p, p ∈ A j ∧ x = p.1}

def dataFibres {n k d : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (j : Fin k) : Set (Chart d) :=
  {p | ∃ a, page a = j ∧ p = (x a, r a)}

structure ThreePages {d : ℕ} {K : Type*} (A : K → Set (Chart d)) where
  i : K
  j : K
  k : K
  p : Chart d
  q : Chart d
  r : Chart d
  pq : i ≠ j
  pr : i ≠ k
  qr : j ≠ k
  hp : p ∈ A i
  hq : q ∈ A j
  hr : r ∈ A k
  pos_p : 0 < p.2
  pos_q : 0 < q.2
  pos_r : 0 < r.2

def dot {d : ℕ} (p q : Chart d) : ℝ :=
  (∑ i : Fin d, p.1 i * q.1 i) + p.2 * q.2

def sqDist {d : ℕ} (p q : Chart d) : ℝ :=
  (∑ i : Fin d, (p.1 i - q.1 i)^2) + (p.2 - q.2)^2

def ProjectionCertificate {d : ℕ} (S : Set (Chart d)) (z y : Chart d) : Prop :=
  Hull S y ∧ ∀ v ∈ S, 0 ≤ dot (y - z) (v - y)

def foldedTarget {d : ℕ} {K : Type*} [instDecidableEqK : DecidableEq K]
    (targetPage page : K) (z : Chart d) : Chart d :=
  (z.1, if page = targetPage then z.2 else -z.2)

def bookSqDist {d : ℕ} {K : Type*} [instDecidableEqK : DecidableEq K]
    (targetPage : K) (z : Chart d) (page : K) (p : Chart d) : ℝ :=
  sqDist (foldedTarget targetPage page z) p

/-- A finite network of positive affine updates and positive original seeds.
Types of vertices, labelled edges, and seeds are kept separate; parallel edges
are permitted. Finiteness assumptions are imposed by individual theorems. -/
structure AffineNetwork (V E I : Type*) where
  src : E → V
  dst : E → V
  slope : E → ℝ
  offset : E → ℝ
  seedVertex : I → V
  seedValue : I → ℝ
  slope_pos : ∀ e, 0 < slope e
  offset_pos : ∀ e, 0 < offset e
  seed_pos : ∀ i, 0 < seedValue i

def affineEval {V E I : Type*} (G : AffineNetwork V E I) (e : E) (x : ℝ) : ℝ :=
  G.slope e * x + G.offset e

/-- Exact number of edge updates; a seed has length zero. -/
inductive AffineWalk {V E I : Type*} (G : AffineNetwork V E I) : ℕ → V → ℝ → Prop
  | seed (i : I) : AffineWalk G 0 (G.seedVertex i) (G.seedValue i)
  | step (e : E) {n : ℕ} {x : ℝ}
      (h : AffineWalk G n (G.src e) x) :
      AffineWalk G (n + 1) (G.dst e) (affineEval G e x)

def affineValues {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Set ℝ :=
  {x | ∃ n, AffineWalk G n v x}

def affineInf {V E I : Type*} (G : AffineNetwork V E I) (v : V) : ℝ :=
  sInf (affineValues G v)

def affineCandidates {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Set ℝ :=
  {x | ∃ i, G.seedVertex i = v ∧ x = G.seedValue i} ∪
  {x | ∃ e, G.dst e = v ∧ x = affineEval G e (affineInf G (G.src e))}

def affineSeedTight {V E I : Type*} (G : AffineNetwork V E I) (v : V) : Prop :=
  ∃ i, G.seedVertex i = v ∧ G.seedValue i = affineInf G v

/-- Local geometric input: a nonincreasing two-step reciprocal update is
already dominated by an original-pair crossing seed at its target. -/
def TwoStepSeedAbsorption {V E I : Type*} (G : AffineNetwork V E I) : Prop :=
  ∀ e f, G.dst e = G.src f → ∀ x, 0 < x →
    affineEval G f (affineEval G e x) ≤ x →
    ∃ i, G.seedVertex i = G.dst f ∧
      G.seedValue i ≤ affineEval G f (affineEval G e x)

/-- On at most two active rays, every two-edge return has an original-pair
fixed seed, and its value is between the entry value and that seed. -/
def TwoStepReturnSeeds {V E I : Type*} (G : AffineNetwork V E I) : Prop :=
  ∀ e f, G.dst e = G.src f → ∃ i,
    G.seedVertex i = G.dst f ∧ G.dst f = G.src e ∧
    ∀ x, min x (G.seedValue i) ≤ affineEval G f (affineEval G e x) ∧
      affineEval G f (affineEval G e x) ≤ max x (G.seedValue i)

def affineRank {V : Type*} [instFintypeV : Fintype V] (x : V → ℝ) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => x w < x v)).card

def affineBoundedValues {V E I : Type*} (G : AffineNetwork V E I)
    (rounds : ℕ) (v : V) : Set ℝ :=
  {x | ∃ n, n ≤ rounds ∧ AffineWalk G n v x}
-- END SHARED DEFINITIONS

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem cross_mix (p q w : Chart d) (a b : ℝ)
    (hp : 0 ≤ p.2) (hq : 0 ≤ q.2) (hw : 0 < w.2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' = 1 ∧
      cross (a • p + b • q) w = a' • cross p w + b' • cross q w := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem spine_slice_iff (hA : Nonnegative A) (j : K) (x : Vec d) :
    lift x ∈ pageHull A j ↔ x ∈ spineHull A := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem unoccupied_page_eq (hA : Nonnegative A) (j : K)
    (hj : ∀ p ∈ A j, p.2 = 0) : pageHull A j = lift '' spineHull A := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem bookHull_eq_pageHull (hA : Nonnegative A) (j : K) :
    bookHull A j = pageHull A j := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem bookHull_polytope (hA : Nonnegative A) (j : K) :
    bookHull A j = convexHull ℝ (finitePageSeeds A j) := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem data_nonnegative {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) :
    Nonnegative (dataFibres page x r) := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem data_spineSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) :
    (spineSeeds (dataFibres page x r)).Finite := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem data_pageSeeds_finite {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (j : Fin k) :
    (finitePageSeeds (dataFibres page x r) j).Finite := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem finite_data_compact {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsCompact (bookHull (dataFibres page x r) j) := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem finite_data_closed {n k : ℕ} (page : Fin n → Fin k)
    (x : Fin n → Vec d) (r : Fin n → ℝ) (hr : ∀ a, 0 ≤ r a) (j : Fin k) :
    IsClosed (bookHull (dataFibres page x r) j) := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem recover_projection (Q : AffineSubspace ℝ (Vec d)) (p q r : Chart d)
    (hp : 0 < p.2) (hq : 0 < q.2) (hr : 0 < r.2)
    (hpq : cross p q ∈ Q) (hpr : cross p r ∈ Q) (hqr : cross q r ∈ Q) :
    p.1 ∈ Q := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem spine_affineSpan_eq (hA : Nonnegative A) (T : ThreePages A) :
    affineSpan ℝ (spineHull A) = affineSpan ℝ (projections A) := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem page_affineSpan_iff (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) (p : Chart d) :
    p ∈ affineSpan ℝ (pageHull A j) ↔ p.1 ∈ affineSpan ℝ (projections A) := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem page_affineSpan_product (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    affineSpan ℝ (pageHull A j) =
      (affineSpan ℝ (projections A)).prod (⊤ : AffineSubspace ℝ ℝ) := by
  sorry

end

section
variable {d : ℕ} {K : Type*} {A : K → Set (Chart d)}

theorem page_dimension_eq (hA : Nonnegative A) (T : ThreePages A)
    (j : K) (a : Chart d) (ha : a ∈ A j) (har : 0 < a.2) :
    Module.finrank ℝ (affineSpan ℝ (pageHull A j)).direction =
      Module.finrank ℝ (affineSpan ℝ (projections A)).direction + 1 := by
  sorry

end

section
variable {d : ℕ}

theorem projection_certificate_sound {S : Set (Chart d)} (z y : Chart d)
    (hc : ProjectionCertificate S z y) {p : Chart d} (hp : Hull S p) :
    sqDist z y ≤ sqDist z p := by
  sorry

end

section
variable {d : ℕ}

theorem global_certificate_sound {K : Type*} [instDecidableEqK : DecidableEq K]
    {A : K → Set (Chart d)} (hA : Nonnegative A) (targetPage : K)
    (z : Chart d) (y : K → Chart d)
    (hc : ∀ j, (bookHull A j).Nonempty → ProjectionCertificate (finitePageSeeds A j)
      (foldedTarget targetPage j z) (y j)) (best : K)
    (hb : (bookHull A best).Nonempty)
    (hbest : ∀ j, (bookHull A j).Nonempty →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j (y j)) :
    y best ∈ bookHull A best ∧ ∀ j p, p ∈ bookHull A j →
      bookSqDist targetPage z best (y best) ≤ bookSqDist targetPage z j p := by
  sorry

end

section


theorem reciprocal_boundary_update (c d r : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) :
    (d * r / (c + r))⁻¹ = (c / d) * r⁻¹ + 1 / d := by
  sorry

end

section


theorem two_step_affine_formula (c d c' d' x : ℝ) (hd : 0 < d) (hc' : 0 < c') :
    (d' / c') * ((c / d) * x + 1 / d) + 1 / c' =
      (c * d' / (d * c')) * x + (d + d') / (d * c') := by
  sorry

end

section


theorem affine_fixed_le_of_nonincrease (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (h : a * x + b ≤ x) :
    a < 1 ∧ b / (1 - a) ≤ a * x + b := by
  sorry

end

section


theorem two_step_crossing_dominates (c d c' d' x : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hc' : 0 < c') (hd' : 0 < d') (hx : 0 < x)
    (h : (c * d' / (d * c')) * x + (d + d') / (d * c') ≤ x) :
    c * d' < d * c' ∧
    (d + d') / (d * c' - c * d') ≤
      (c * d' / (d * c')) * x + (d + d') / (d * c') ∧
    (d + d') / (c * d' + d * c') ≤
      (c * d' / (d * c')) * x + (d + d') / (d * c') := by
  sorry

end

section


theorem affine_return_between_seed (a b x : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    min x (b / (1 - a)) ≤ a * x + b ∧
      a * x + b ≤ max x (b / (1 - a)) := by
  sorry

end

section
variable {V E I : Type*} (G : AffineNetwork V E I)

theorem affine_two_ray_extreme_domination (hreturn : TwoStepReturnSeeds G)
    {n : ℕ} {v : V} {x : ℝ} (hwalk : AffineWalk G n v x) :
    (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ y ≤ x) ∧
    (∃ k y, k ≤ 1 ∧ AffineWalk G k v y ∧ x ≤ y) := by
  sorry

end

section
variable {V E I : Type*} (G : AffineNetwork V E I)

theorem affine_attained_certificate_sound (z : V → ℝ)
    (hseed : ∀ i, z (G.seedVertex i) ≤ G.seedValue i)
    (hedge : ∀ e, z (G.dst e) ≤ affineEval G e (z (G.src e)))
    (hwitness : ∀ v, ∃ n, AffineWalk G n v (z v)) (v : V) :
    affineInf G v = z v := by
  sorry

end

section
variable {V E I : Type*} (G : AffineNetwork V E I)

theorem affine_bellman_minimum [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (v : V) :
    affineInf G v ∈ affineCandidates G v ∧
      ∀ y ∈ affineCandidates G v, affineInf G v ≤ y := by
  sorry

end

section
variable {V E I : Type*} (G : AffineNetwork V E I)

theorem affine_two_step_rank_descent [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G)
    (v : V) (hnot : ¬ affineSeedTight G v) (e f : E)
    (he : G.dst e = v) (hf : G.dst f = G.src e)
    (heq : affineEval G e (affineInf G (G.src e)) = affineInf G v)
    (hfq : affineEval G f (affineInf G (G.src f)) = affineInf G (G.src e)) :
    affineInf G (G.src f) < affineInf G v := by
  sorry

end

section
variable {V E I : Type*} (G : AffineNetwork V E I)

theorem affine_minimum_attained_rank [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G) (v : V) :
    ∃ n, n ≤ 2 * affineRank (affineInf G) v + 1 ∧
      AffineWalk G n v (affineInf G v) := by
  sorry

end

section
variable {V E I : Type*} (G : AffineNetwork V E I)

theorem affine_finite_stabilization [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G) (v : V) :
    ∃ n, n < 2 * Fintype.card V ∧ AffineWalk G n v (affineInf G v) ∧
      ∀ m y, AffineWalk G m v y → affineInf G v ≤ y := by
  sorry

end

section
variable {V E I : Type*} (G : AffineNetwork V E I)

theorem affine_round_minimum_stable [instFintypeV : Fintype V] [instFintypeE : Fintype E] [instFintypeI : Fintype I]
    (hne : ∀ v, (affineValues G v).Nonempty) (habs : TwoStepSeedAbsorption G)
    (rounds : ℕ) (hrounds : 2 * Fintype.card V ≤ rounds) (v : V) :
    sInf (affineBoundedValues G rounds v) = affineInf G v := by
  sorry

end


end OpenBookHullChallenge
end
