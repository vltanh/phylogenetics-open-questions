import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators

namespace ClockSearch

/-- A fixed, positive stationary law for an equal-input substitution model. -/
structure Stationary (S : Type*) [Fintype S] where
  prob : S → ℝ
  nonneg : ∀ s, 0 ≤ prob s
  total : ∑ s, prob s = 1
  lower : ℝ
  lower_pos : 0 < lower
  lower_le : ∀ s, lower ≤ prob s

def average {S : Type*} [Fintype S] (π : Stationary S) (f : S → ℝ) : ℝ :=
  ∑ s, π.prob s * f s

/-- Retain the parental state with probability x; otherwise redraw from π. -/
def refresh {S : Type*} [Fintype S] (π : Stationary S)
    (x : ℝ) (f : S → ℝ) (s : S) : ℝ :=
  x * f s + (1 - x) * average π f

/-- A rooted binary pruning expression. Every node carries its incoming edge.
The incoming edge at the root is harmless under the stationary root average. -/
inductive Tree (E A : Type*)
  | leaf (edge : E) (taxon : A)
  | fork (edge : E) (left right : Tree E A)

def Tree.leaves {E A : Type*} : Tree E A → ℕ
  | .leaf _ _ => 1
  | .fork _ l r => l.leaves + r.leaves

def Tree.edges {E A : Type*} : Tree E A → ℕ
  | .leaf _ _ => 1
  | .fork _ l r => 1 + l.edges + r.edges

def Cube {E : Type*} (z : E → ℝ) : Prop := ∀ e, 0 ≤ z e ∧ z e ≤ 1

def PendantInterior {E A : Type*} (z : E → ℝ) : Tree E A → Prop
  | .leaf e _ => z e < 1
  | .fork _ l r => PendantInterior z l ∧ PendantInterior z r

def PendantSpans {E A M : Type*} (ranks : E → Finset M) : Tree E A → Prop
  | .leaf e _ => (ranks e).Nonempty
  | .fork _ l r => PendantSpans ranks l ∧ PendantSpans ranks r

/-- Pendant fidelity is u*z; interior fidelity is z. Thus z ranges over one
fixed cube, and z=0 includes the limit of an infinitely long edge. -/
def prune {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (z : E → ℝ) (y : A → S) : Tree E A → S → ℝ
  | .leaf e a => refresh π (u * z e) (fun s => if s = y a then 1 else 0)
  | .fork e l r => refresh π (z e) (fun s => prune π u z y l s * prune π u z y r s)

def siteProb {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (u : ℝ) (t : Tree E A) (z : E → ℝ) (y : A → S) : ℝ :=
  average π (prune π u z y t)

def floorProb {S : Type*} [Fintype S] (π : Stationary S) (u : ℝ) (n : ℕ) : ℝ :=
  ((1 - u) * π.lower) ^ n

def Interior {M : Type*} (z : M → ℝ) : Prop := ∀ i, 0 < z i ∧ z i < 1

def rankLift {E M : Type*} (ranks : E → Finset M) (z : M → ℝ) : E → ℝ :=
  fun e => ∏ i ∈ ranks e, z i

def rankedLikelihood {S E A M : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) (z : M → ℝ) : ℝ :=
  ∏ j, siteProb π 1 t (rankLift ranks z) (data j)

def interiorize {M : Type*} (δ : ℝ) (z : M → ℝ) : M → ℝ :=
  fun i => (1-2*δ)*z i+δ

def interiorGrid {M : Type*} (q : ℕ) (v : M → Fin (q+1)) : M → ℝ :=
  fun i => ((v i : ℕ)+1 : ℝ)/((q:ℝ)+2)

def crossingRanks (m a b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => a ≤ i.val ∧ i.val < b)

def height {m : ℕ} (δ : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then δ i else 0

def projectedMass {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (x : X) : ℝ :=
  ∑ ω, if observe ω = x then mass ω else 0

def sampleProduct {X : Type*} {N : ℕ} (p : X → ℝ) (data : Fin N → X) : ℝ :=
  ∏ j, p (data j)

def BoxContains {M : Type*} (lo hi z : M → ℝ) : Prop :=
  ∀ i, lo i ≤ z i ∧ z i ≤ hi i

def boxCenter {M : Type*} (lo hi : M → ℝ) : M → ℝ := fun i => (lo i+hi i)/2

def gridLo {M : Type*} (q : ℕ) (v : M → Fin q) : M → ℝ :=
  fun i => (v i : ℕ)/(q:ℝ)

def gridHi {M : Type*} (q : ℕ) (v : M → Fin q) : M → ℝ :=
  fun i => ((v i : ℕ)+1:ℝ)/(q:ℝ)

def CubeLipschitz {M : Type*} (f : (M → ℝ) → ℝ) (C : ℝ) : Prop :=
  ∀ z w, Cube z → Cube w → ∀ δ : ℝ, 0 ≤ δ →
    (∀ i, |z i-w i| ≤ δ) → |f z-f w| ≤ C*δ

def upperKernel {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (a b : ℝ) (s v : S) : ℝ :=
  if s=v then b+(1-b)*π.prob v else (1-a)*π.prob v

def upperPrune {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (lo hi : E → ℝ) (y : A → S) : Tree E A → S → ℝ
  | .leaf e a => fun s => upperKernel π (lo e) (hi e) s (y a)
  | .fork e l r => fun s => min 1 (∑ v, upperKernel π (lo e) (hi e) s v *
      (upperPrune π lo hi y l v*upperPrune π lo hi y r v))

def upperSite {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) (t : Tree E A) (lo hi : E → ℝ) (y : A → S) : ℝ :=
  average π (upperPrune π lo hi y t)
end ClockSearch
-- END SHARED DEFINITIONS

namespace ClockSearchChallenge
open ClockSearch
open scoped BigOperators Classical

theorem unit_product {M : Type*} (s : Finset M) {z : M → ℝ} (hz : Cube z) :
    0 ≤ ∏ i ∈ s, z i ∧ (∏ i ∈ s, z i) ≤ 1 := by
  sorry

theorem product_lipschitz {M : Type*} (s : Finset M) {z w : M → ℝ}
    (hz : Cube z) (hw : Cube w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hzw : ∀ i, |z i-w i| ≤ δ) :
    |(∏ i ∈ s, z i)-(∏ i ∈ s, w i)| ≤ s.card*δ := by
  sorry

theorem rank_lift_cube {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Cube z) : Cube (rankLift ranks z) := by
  sorry

theorem interior_edge_fidelity {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Interior z) (e : E) (he : (ranks e).Nonempty) :
    0 < rankLift ranks z e ∧ rankLift ranks z e < 1 := by
  sorry

theorem ranked_likelihood_bounds {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {z : M → ℝ} (hz : Cube z) :
    0 ≤ rankedLikelihood π t ranks data z ∧ rankedLikelihood π t ranks data z ≤ 1 := by
  sorry

theorem ranked_likelihood_lipschitz {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) :
    CubeLipschitz (rankedLikelihood π t ranks data)
      ((N:ℝ)*t.edges*Fintype.card M) := by
  sorry

theorem height_difference {m a b : ℕ} (δ : Fin m → ℝ) (hab : a ≤ b) :
    height δ b-height δ a = ∑ i ∈ crossingRanks m a b, δ i := by
  sorry

theorem positive_increments_strict_heights {m a b : ℕ} (δ : Fin m → ℝ)
    (hδ : ∀ i, 0 < δ i) (hab : a < b) (hb : b ≤ m) : height δ a < height δ b := by
  sorry

theorem exponential_rank_product {E M : Type*} (ranks : E → Finset M)
    (δ : M → ℝ) (e : E) :
    rankLift ranks (fun i => Real.exp (-δ i)) e =
      Real.exp (-(∑ i ∈ ranks e, δ i)) := by
  sorry

theorem nonnegative_increments_cube {M : Type*} (δ : M → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    Cube (fun i => Real.exp (-δ i)) := by
  sorry

theorem interior_clock_realization {E M : Type*} (ranks : E → Finset M)
    {z : M → ℝ} (hz : Interior z) :
    ∃ δ : M → ℝ, (∀ i, 0 < δ i) ∧
      ∀ e, Real.exp (-(∑ i ∈ ranks e, δ i)) = rankLift ranks z e := by
  sorry

theorem interiorize_bounds {M : Type*} {z : M → ℝ} (hz : Cube z)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/2) :
    Interior (interiorize δ z) ∧ ∀ i, |interiorize δ z i-z i| ≤ δ := by
  sorry

theorem interiorize_likelihood {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {z : M → ℝ} (hz : Cube z)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/2) :
    Interior (interiorize δ z) ∧
    |rankedLikelihood π t ranks data (interiorize δ z)-rankedLikelihood π t ranks data z|
      ≤ ((N:ℝ)*t.edges*Fintype.card M)*δ := by
  sorry

theorem prune_positive {S E A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (π : Stationary S) {z : E → ℝ} (hz : Cube z) (y : A → S)
    (t : Tree E A) (hpend : PendantInterior z t) (s : S) : 0 < prune π 1 z y t s := by
  sorry

theorem ranked_likelihood_positive {S E A M : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (hspans : PendantSpans ranks t) (data : Fin N → A → S)
    {z : M → ℝ} (hz : Interior z) : 0 < rankedLikelihood π t ranks data z := by
  sorry

theorem ranked_likelihood_continuous {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) : Continuous (rankedLikelihood π t ranks data) := by
  sorry

theorem ranked_cube_maximum {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) :
    ∃ z : M → ℝ, Cube z ∧
      ∀ w, Cube w → rankedLikelihood π t ranks data w ≤ rankedLikelihood π t ranks data z := by
  sorry

theorem finite_chart_maximum {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T] {N : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) :
    ∃ t : T, ∃ z : M → ℝ, Cube z ∧
      ∀ u w, Cube w → rankedLikelihood π (trees u) (ranks u) data w ≤
        rankedLikelihood π (trees t) (ranks t) data z := by
  sorry

theorem interior_grid_bounds {M : Type*} (q : ℕ) (v : M → Fin (q+1)) :
    Interior (interiorGrid q v) := by
  sorry

theorem interior_grid_cover {M : Type*} (q : ℕ) {z : M → ℝ} (hz : Cube z) :
    ∃ v : M → Fin (q+1), ∀ i, |z i-interiorGrid q v i| ≤ 2/((q:ℝ)+2) := by
  sorry

theorem finite_grid_epsilon {T M : Type*} [Fintype T] [Nonempty T] [Fintype M]
    (f : T → (M → ℝ) → ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : ∀ t, CubeLipschitz (f t) C) :
    ∃ q : ℕ, ∃ t : T, ∃ v : M → Fin (q+1), Interior (interiorGrid q v) ∧
      ∀ u z, Cube z → f u z ≤ f t (interiorGrid q v)+ε := by
  sorry

theorem finite_clock_epsilon {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Fintype M] [Fintype T] [Nonempty T] {N D : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) (hD : ∀ t, (trees t).edges ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∃ t : T, ∃ v : M → Fin (q+1), Interior (interiorGrid q v) ∧
      ∀ u z, Cube z → rankedLikelihood π (trees u) (ranks u) data z ≤
        rankedLikelihood π (trees t) (ranks t) data (interiorGrid q v)+ε := by
  sorry

theorem finite_edge_upper_bounds {M : Type*} [Fintype M]
    (f : (M → ℝ) → ℝ) {C B : ℝ} (hC : 0 ≤ C) (hf : CubeLipschitz f C) :
    (∀ z, Cube z → f z ≤ B) ↔ (∀ z, Interior z → f z ≤ B) := by
  sorry

theorem finite_dyadic_depth {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℕ, C/(2:ℝ)^(D+1) ≤ ε := by
  sorry

theorem projected_mass_nonnegative {Ω X : Type*} [Fintype Ω] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (hmass : ∀ ω, 0 ≤ mass ω) (x : X) :
    0 ≤ projectedMass mass observe x := by
  sorry

theorem projected_mass_probability {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq X]
    (mass : Ω → ℝ) (observe : Ω → X) (htotal : ∑ ω, mass ω = 1) :
    ∑ x, projectedMass mass observe x = 1 := by
  sorry

theorem projection_dominates {Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y]
    (mass : Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (hmass : ∀ ω, 0 ≤ mass ω) (x : X) :
    projectedMass mass observe x ≤
      projectedMass mass (restriction ∘ observe) (restriction x) := by
  sorry

theorem projected_likelihood_bound {Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (mass : Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (hmass : ∀ ω, 0 ≤ mass ω) (data : Fin N → X) :
    sampleProduct (projectedMass mass observe) data ≤
      sampleProduct (projectedMass mass (restriction ∘ observe)) (restriction ∘ data) := by
  sorry

theorem completion_class_bound {Θ Ω X Y : Type*} [Fintype Ω]
    [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (mass : Θ → Ω → ℝ) (observe : Ω → X) (restriction : X → Y)
    (data : Fin N → X) (region : Set Θ) (U : ℝ)
    (hmass : ∀ θ ∈ region, ∀ ω, 0 ≤ mass θ ω)
    (hprefix : ∀ θ ∈ region,
      sampleProduct (projectedMass (mass θ) (restriction ∘ observe)) (restriction ∘ data) ≤ U) :
    ∀ θ ∈ region, sampleProduct (projectedMass (mass θ) observe) data ≤ U := by
  sorry

theorem monotone_class_bound {Θ : Type*} (L : Θ → ℝ) (parent child : Set Θ)
    (U V : ℝ) (hsub : child ⊆ parent)
    (hU : ∀ θ ∈ parent, L θ ≤ U) (hV : ∀ θ ∈ child, L θ ≤ V) :
    (∀ θ ∈ child, L θ ≤ min U V) ∧ min U V ≤ U := by
  sorry

theorem prune_completion_class {Θ : Type*} (L : Θ → ℝ) (region : Set Θ)
    (U incumbent : ℝ) (hU : ∀ θ ∈ region, L θ ≤ U) (hcut : U < incumbent) :
    ∀ θ ∈ region, L θ < incumbent := by
  sorry

theorem ordered_relative_likelihood {X : Type*} {N : ℕ}
    (p : X → ℝ) (data : Fin N → X) (q : ℝ) :
    sampleProduct (fun x => p x/q) data = sampleProduct p data/q^N := by
  sorry

theorem refresh_average (S : Type*) [Fintype S] (π : Stationary S)
    (x : ℝ) (f : S → ℝ) : average π (refresh π x f) = average π f := by
  sorry

theorem refresh_semigroup {S : Type*} [Fintype S]
    (π : Stationary S) (x y : ℝ) (f : S → ℝ) (s : S) :
    refresh π x (refresh π y f) s = refresh π (x*y) f s := by
  sorry

theorem upper_kernel_bounds {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (s v : S) : 0 ≤ upperKernel π a b s v ∧ upperKernel π a b s v ≤ 1 := by
  sorry

theorem upper_kernel_dominates {S : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) (s v : S) :
    z*(if s=v then 1 else 0)+(1-z)*π.prob v ≤ upperKernel π a b s v := by
  sorry

theorem upper_prune_bounds {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (y : A → S) (t : Tree E A) (s : S) :
    0 ≤ upperPrune π lo hi y t s ∧ upperPrune π lo hi y t s ≤ 1 := by
  sorry

theorem interval_prune_upper {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi z : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (hz : Cube z) (hbox : BoxContains lo hi z)
    (y : A → S) (t : Tree E A) (s : S) :
    prune π 1 z y t s ≤ upperPrune π lo hi y t s := by
  sorry

theorem interval_site_upper {S E A : Type*} [Fintype S] [DecidableEq S]
    (π : Stationary S) {lo hi z : E → ℝ} (hlo : Cube lo) (hhi : Cube hi)
    (hz : Cube z) (hbox : BoxContains lo hi z)
    (y : A → S) (t : Tree E A) :
    siteProb π 1 t z y ≤ upperSite π t lo hi y := by
  sorry

theorem rank_interval_contains {E M : Type*} (ranks : E → Finset M)
    {lo hi z : M → ℝ} (hlo : Cube lo) (hhi : Cube hi) (hz : Cube z)
    (hbox : BoxContains lo hi z) :
    BoxContains (rankLift ranks lo) (rankLift ranks hi) (rankLift ranks z) := by
  sorry

theorem interval_likelihood_upper {S E A M : Type*}
    [Fintype S] [DecidableEq S] {N : ℕ}
    (π : Stationary S) (t : Tree E A) (ranks : E → Finset M)
    (data : Fin N → A → S) {lo hi z : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hz : Cube z) (hbox : BoxContains lo hi z) :
    rankedLikelihood π t ranks data z ≤
      ∏ j, upperSite π t (rankLift ranks lo) (rankLift ranks hi) (data j) := by
  sorry

theorem box_midpoint_interior {M : Type*} {lo hi : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hstrict : ∀ i, lo i < hi i) :
    Interior (boxCenter lo hi) := by
  sorry

theorem box_midpoint_distance {M : Type*} {lo hi z : M → ℝ} {r : ℝ}
    (hz : BoxContains lo hi z) (hwidth : ∀ i, hi i-lo i ≤ 2*r) :
    ∀ i, |z i-boxCenter lo hi i| ≤ r := by
  sorry

theorem midpoint_upper_certificate {M : Type*} (f : (M → ℝ) → ℝ) {C r : ℝ}
    (hf : CubeLipschitz f C) (hr : 0 ≤ r) {lo hi z : M → ℝ}
    (hlo : Cube lo) (hhi : Cube hi) (hstrict : ∀ i, lo i < hi i)
    (hz : Cube z) (hbox : BoxContains lo hi z) (hwidth : ∀ i, hi i-lo i ≤ 2*r) :
    f z ≤ f (boxCenter lo hi)+C*r := by
  sorry

theorem box_bisect_cover {M : Type*} [DecidableEq M]
    (lo hi z : M → ℝ) (j : M) (hbox : BoxContains lo hi z) :
    BoxContains lo (Function.update hi j ((lo j+hi j)/2)) z ∨
    BoxContains (Function.update lo j ((lo j+hi j)/2)) hi z := by
  sorry

theorem scalar_grid_cover {q : ℕ} (hq : 0 < q) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    ∃ v : Fin q, (v:ℝ)/(q:ℝ) ≤ x ∧ x ≤ ((v:ℝ)+1)/(q:ℝ) := by
  sorry

theorem dyadic_grid_cover {M : Type*} (D : ℕ) {z : M → ℝ} (hz : Cube z) :
    ∃ v : M → Fin (2^D), BoxContains (gridLo (2^D) v) (gridHi (2^D) v) z := by
  sorry

theorem grid_box_properties {M : Type*} {q : ℕ} (hq : 0 < q) (v : M → Fin q) :
    Cube (gridLo q v) ∧ Cube (gridHi q v) ∧
    (∀ i, gridLo q v i < gridHi q v i) ∧
    ∀ i, gridHi q v i-gridLo q v i = 1/(q:ℝ) := by
  sorry

theorem finite_dyadic_epsilon {T M : Type*}
    [Fintype T] [Nonempty T] [Fintype M]
    (f : T → (M → ℝ) → ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hf : ∀ t, CubeLipschitz (f t) C) :
    ∃ D : ℕ, C/(2:ℝ)^(D+1) ≤ ε ∧
      ∃ t : T, ∃ v : M → Fin (2^D),
        Interior (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        ∀ u z, Cube z → f u z ≤
          f t (boxCenter (gridLo (2^D) v) (gridHi (2^D) v))+ε := by
  sorry

theorem no_expansion_at_depth {C ε value incumbent upper : ℝ} {D : ℕ}
    (hdepth : C/(2:ℝ)^(D+1) ≤ ε) (hvalue : value ≤ incumbent)
    (hupper : upper ≤ value+C/(2:ℝ)^(D+1)) :
    ¬incumbent+ε < upper := by
  sorry

theorem split_depth_cap {M : Type*} [DecidableEq M] (depth : M → ℕ)
    (D : ℕ) (j : M) (hcap : ∀ i, depth i ≤ D)
    (hmin : ∀ i, depth j ≤ depth i) (hbelow : ∃ i, depth i < D) :
    ∀ i, Function.update depth j (depth j+1) i ≤ D := by
  sorry

theorem total_depth_cap {M : Type*} [Fintype M] (depth : M → ℕ)
    (D : ℕ) (hcap : ∀ i, depth i ≤ D) :
    (∑ i, depth i) ≤ Fintype.card M*D := by
  sorry

theorem finite_state_count {T M : Type*} [Fintype T] [Fintype M] (D : ℕ) :
    Fintype.card (T × ((M → Fin (D+1)) × (M → Fin (2^D)))) =
      Fintype.card T*((D+1)^Fintype.card M*(2^D)^Fintype.card M) := by
  sorry

theorem finite_visited_bound {T M : Type*} [Fintype T] [Fintype M] (D : ℕ)
    (visited : List (T × ((M → Fin (D+1)) × (M → Fin (2^D)))))
    (hvisited : visited.Nodup) :
    visited.length ≤ Fintype.card T*((D+1)^Fintype.card M*(2^D)^Fintype.card M) := by
  sorry

theorem global_epsilon_certificate {Θ B : Type*} (L : Θ → ℝ) (U : B → ℝ)
    (incumbent ε : ℝ) (hε : 0 ≤ ε)
    (hcover : ∀ θ, L θ ≤ incumbent ∨ ∃ b, L θ ≤ U b)
    (hstop : ∀ b, U b ≤ incumbent+ε) :
    ∀ θ, L θ ≤ incumbent+ε := by
  sorry

theorem relative_global_certificate {Θ B : Type*} (L : Θ → ℝ) (U : B → ℝ)
    {incumbent ρ : ℝ} (hinc : 0 ≤ incumbent) (hρ : 0 ≤ ρ)
    (hcover : ∀ θ, L θ ≤ incumbent ∨ ∃ b, L θ ≤ U b)
    (hstop : ∀ b, U b ≤ (1+ρ)*incumbent) :
    ∀ θ, L θ ≤ (1+ρ)*incumbent := by
  sorry

theorem relative_depth {C ρ initial : ℝ} (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hinit : 0 < initial) :
    ∃ D : ℕ, ∀ incumbent, initial ≤ incumbent → C/(2:ℝ)^(D+1) ≤ ρ*incumbent := by
  sorry

theorem relative_interval_ratio {upper incumbent ρ : ℝ} (hinc : 0 < incumbent)
    (hstop : upper ≤ (1+ρ)*incumbent) : upper/incumbent ≤ 1+ρ := by
  sorry

theorem finite_clock_dyadic_epsilon {S E A M T : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype M] [Fintype T] [Nonempty T] {N B : ℕ}
    (π : Stationary S) (trees : T → Tree E A) (ranks : T → E → Finset M)
    (data : Fin N → A → S) (hB : ∀ t, (trees t).edges ≤ B)
    (hspans : ∀ t, PendantSpans (ranks t) (trees t))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ((N:ℝ)*B*Fintype.card M)/(2:ℝ)^(D+1) ≤ ε ∧
      ∃ t : T, ∃ v : M → Fin (2^D),
        Interior (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        0 < rankedLikelihood π (trees t) (ranks t) data
          (boxCenter (gridLo (2^D) v) (gridHi (2^D) v)) ∧
        ∀ u z, Cube z → rankedLikelihood π (trees u) (ranks u) data z ≤
          rankedLikelihood π (trees t) (ranks t) data
            (boxCenter (gridLo (2^D) v) (gridHi (2^D) v))+ε := by
  sorry

end ClockSearchChallenge
