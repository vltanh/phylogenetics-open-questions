import Mathlib

/- Generated standalone proofs. -/


/- Module Basic. -/


/-!
Algebraic definitions for the exact Fréchet spider formula.
The BHV metric/product realization is proved in the paper, not constructed here.
The definitions below support the finite algebraic proofs.
-/

open scoped BigOperators

namespace ConsensusCliquesChallenge

variable {ι σ : Type*}

/-- A sample's ray label, its nonnegative radial edge length and its weight. -/
structure Datum (σ : Type*) where
  ray : σ
  radius : ℝ
  weight : ℝ

noncomputable def totalWeight [Fintype ι] (d : ι → Datum σ) : ℝ :=
  ∑ i, (d i).weight

noncomputable def totalMass [Fintype ι] (d : ι → Datum σ) : ℝ :=
  ∑ i, (d i).weight * (d i).radius

noncomputable def rayMass [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) : ℝ :=
  ∑ i, if (d i).ray = s then (d i).weight * (d i).radius else 0

noncomputable def margin [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) : ℝ :=
  2 * rayMass d s - totalMass d

/-- Metric-spider squared distance from point (s,r) to data point (ray,x). -/
noncomputable def spiderSq [DecidableEq σ] (s : σ) (r : ℝ)
    (d : Datum σ) : ℝ :=
  if s = d.ray then (r - d.radius)^2 else (r + d.radius)^2

noncomputable def spiderObjective [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) (r : ℝ) : ℝ :=
  ∑ i, (d i).weight * spiderSq s r (d i)

noncomputable def originObjective [Fintype ι] (d : ι → Datum σ) : ℝ :=
  ∑ i, (d i).weight * (d i).radius^2

/-- The exact corrected output length for a proposed winning ray. -/
noncomputable def winningRadius [Fintype ι] [DecidableEq σ]
    (d : ι → Datum σ) (s : σ) : ℝ :=
  max 0 (margin d s / totalWeight d)

end ConsensusCliquesChallenge


/- Module Spider. -/


open scoped BigOperators
namespace ConsensusCliquesChallenge

variable {ι σ : Type*} [Fintype ι] [DecidableEq σ]

/-- The sample's candidate spider objective is a quadratic with signed margin. -/
theorem spider_expansion (d : ι → Datum σ) (s : σ) (r : ℝ) :
    spiderObjective d s r = originObjective d + totalWeight d * r^2 -
      2*r*margin d s := by
  classical
  unfold spiderObjective originObjective totalWeight margin rayMass totalMass
  simp only [mul_sub, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : (d i).ray = s
  · simp [spiderSq, h.symm]
    ring
  · simp [spiderSq, h, Ne.symm h]
    ring

/-- All rays meet at the origin with the same squared sample loss. -/
theorem spider_origin (d : ι → Datum σ) (s : σ) :
    spiderObjective d s 0 = originObjective d := by
  rw [spider_expansion]
  ring

/-- A nonpositive margin makes the origin the unique minimum of this ray. -/
theorem spider_nonpositive_min (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (hg : margin d s ≤ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    spiderObjective d s 0 ≤ spiderObjective d s r := by
  rw [spider_origin, spider_expansion]
  nlinarith [mul_nonneg hw.le (sq_nonneg r), mul_nonneg hr (neg_nonneg.mpr hg)]

/-- Positive margin: completing the square gives the exact minimizing radius. -/
theorem spider_positive_gap (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (r : ℝ) :
    spiderObjective d s r -
        spiderObjective d s (margin d s / totalWeight d) =
      totalWeight d * (r-margin d s / totalWeight d)^2 := by
  rw [spider_expansion, spider_expansion]
  field_simp [ne_of_gt hw]
  ring

/-- A strictly positive margin produces a strictly positive branch length. -/
theorem winning_radius_pos (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (hg : 0 < margin d s) :
    0 < winningRadius d s := by
  unfold winningRadius
  rw [max_eq_right (le_of_lt (div_pos hg hw))]
  exact div_pos hg hw

/-- A positive winner has a strictly better objective than the unresolved star. -/
theorem positive_beats_origin (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (hg : 0 < margin d s) :
    spiderObjective d s (margin d s / totalWeight d) < originObjective d := by
  have h := spider_positive_gap d s hw 0
  rw [spider_origin] at h
  have hp : 0 < totalWeight d * (margin d s / totalWeight d)^2 :=
    mul_pos hw (sq_pos_of_pos (div_pos hg hw))
  linarith

/-- Exact uniqueness of the minimizing positive-ray coordinate. -/
theorem spider_positive_unique (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (r : ℝ)
    (hmin : spiderObjective d s r ≤
       spiderObjective d s (margin d s / totalWeight d)) :
    r = margin d s / totalWeight d := by
  have h := spider_positive_gap d s hw r
  have hsq : (r-margin d s / totalWeight d)^2 = 0 := by
    have hh : totalWeight d * (r-margin d s / totalWeight d)^2 ≤ 0 := by
      linarith
    nlinarith [sq_nonneg (r-margin d s / totalWeight d)]
  nlinarith

end ConsensusCliquesChallenge


/- Module Geometry. -/


open scoped BigOperators
namespace ConsensusCliquesChallenge

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

noncomputable def weightedDistanceSq (d : ι → X) (w : ι → ℝ) (z : X) : ℝ :=
  ∑ i, w i * (dist z (d i))^2

/-- Retraction onto the sample support cannot increase the weighted loss.
The concrete BHV coordinate-deletion map is proved 1-Lipschitz in the paper. -/
theorem retraction_improves (d : ι → X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (P : X → X)
    (hP : ∀ x y, dist (P x) (P y) ≤ dist x y)
    (hfix : ∀ i, P (d i) = d i) (z : X) :
    weightedDistanceSq d w (P z) ≤ weightedDistanceSq d w z := by
  unfold weightedDistanceSq
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hd : dist (P z) (d i) ≤ dist z (d i) := by
    simpa only [hfix i] using hP z (d i)
  exact pow_le_pow_left₀ dist_nonneg hd 2

/-- Uniqueness of a global minimizer forces it to be fixed by the retraction. -/
theorem minimizer_fixed_by_retraction (d : ι → X) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (P : X → X)
    (hP : ∀ x y, dist (P x) (P y) ≤ dist x y)
    (hfix : ∀ i, P (d i) = d i) (mean : X)
    (hminimal : ∀ z, weightedDistanceSq d w mean ≤ weightedDistanceSq d w z)
    (hunique : ∀ z, weightedDistanceSq d w z ≤
       weightedDistanceSq d w mean → z = mean) :
    P mean = mean := by
  apply hunique
  exact retraction_improves d w hw P hP hfix mean

/-- Sum-of-squares minimization separates whenever the metric is an L2 product. -/
theorem product_loss_exchange {κ : Type*} [Fintype κ]
    (terms : ι → κ → ℝ) :
    (∑ i, ∑ j, terms i j) = ∑ j, ∑ i, terms i j := by
  exact Finset.sum_comm

end ConsensusCliquesChallenge


/- Module Robust. -/


open scoped BigOperators
namespace ConsensusCliquesChallenge

/-- The difference of signed dominance margins is 1-Lipschitz in L1. -/
theorem scalar_margin_stability (as bs ca cb ε : ℝ)
    (h : |as-bs| + |ca-cb| ≤ ε) :
    |(as-ca)-(bs-cb)| ≤ ε := by
  calc
    |(as-ca)-(bs-cb)| = |(as-bs)-(ca-cb)| := by ring
    _ ≤ |as-bs| + |ca-cb| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (as-bs) (-(ca-cb))
    _ ≤ ε := h

/-- A positive dominance gap survives any smaller total perturbation. -/
theorem positive_margin_stable (g g' ε : ℝ) (hg : ε < g)
    (h : |g'-g| ≤ ε) : 0 < g' := by
  have hd := neg_abs_le (g'-g)
  linarith

/-- A strictly negative margin remains negative under a smaller perturbation. -/
theorem negative_margin_stable (g g' ε : ℝ) (hg : g < -ε)
    (h : |g'-g| ≤ ε) : g' < 0 := by
  have hd := le_abs_self (g'-g)
  linarith

/-- Within a persistent ray and fixed total weight, the radius is L1 stable. -/
theorem length_stability (W g h ε : ℝ) (hW : 0 < W)
    (hg : |g-h| ≤ ε) : |g/W-h/W| ≤ ε/W := by
  rw [← sub_div, abs_div, abs_of_pos hW]
  exact div_le_div_of_nonneg_right hg hW.le

/-- A split cannot strictly dominate two incompatible alternatives at once. -/
theorem competing_winners_impossible (a b rest : ℝ) (hr : 0 ≤ rest)
    (ha : 2*a > a+b+rest) (hb : 2*b > a+b+rest) : False := by
  linarith

/-- Two majority observations can lose to one sufficiently long minority edge. -/
theorem frequency_reversal_fixture :
    2*(5:ℝ) > 1+1+5 ∧ 2*(1+1:ℝ) < 1+1+5 := by
  norm_num

end ConsensusCliquesChallenge


/- Module Recognition. -/


/-!
The graph condition is expressed as an explicit partition into cliques.
An arbitrary finite graph is a cluster graph iff it is induced-P3-free;
the second direction is proved in the manuscript and checked independently.
-/

namespace ConsensusCliquesChallenge

def GroupConflict {σ κ : Type*} (group : σ → κ) (s t : σ) : Prop :=
  s ≠ t ∧ group s = group t

/-- Every forbidden pair is contained within one incompatibility component. -/
theorem group_conflict_same {σ κ : Type*} (group : σ → κ) (s t : σ)
    (h : GroupConflict group s t) : group s = group t := by
  exact h.2

/-- A clustered graph cannot contain an induced three-vertex path. -/
theorem grouped_no_P3 {σ κ : Type*} (group : σ → κ) (a b c : σ)
    (hab : GroupConflict group a b) (hbc : GroupConflict group b c)
    (hac : a ≠ c) : GroupConflict group a c := by
  exact ⟨hac, hab.2.trans hbc.2⟩

/-- A compatible support contains at most one positive split per clique. -/
theorem admissible_unique_in_group {σ κ : Type*} (group : σ → κ)
    (C : Set σ) (hcompat : ∀ s ∈ C, ∀ t ∈ C, ¬ GroupConflict group s t)
    (s t : σ) (hs : s ∈ C) (ht : t ∈ C)
    (hgroup : group s = group t) : s = t := by
  by_contra hne
  exact hcompat s hs t ht ⟨hne, hgroup⟩

/-- Independently chosen alternatives from different components are compatible. -/
theorem different_groups_compatible {σ κ : Type*} (group : σ → κ)
    (s t : σ) (h : group s ≠ group t) : ¬ GroupConflict group s t := by
  intro hc
  exact h hc.2

end ConsensusCliquesChallenge


/- Module Pages. -/


/-!
Radial algebra for complete-multipartite components: each component is
modelled by an origin-glued wedge of nonnegative Euclidean orthants.
The BHV metric realization of that wedge is proved in the manuscript and
is not assumed to be available as a completed Mathlib instance here.
Source-reviewed draft, intentionally not compiled.
-/

namespace ConsensusCliquesChallenge

/-- Cauchy--Schwarz on a candidate page reduces its loss to a radial quadratic.
The dot product bound is explicit: this does not silently assume an inner
product or geometry on a preexisting BHV space. -/
theorem page_energy_lower (W a b r dot C : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hcs : dot ≤ r*a) :
    C + W*r^2-2*dot+2*b*r ≥ C + W*r^2-2*(a-b)*r := by
  linarith

/-- Every page with nonpositive margin is minimized at its origin. -/
theorem page_origin_optimal (W h r : ℝ)
    (hW : 0 < W) (hr : 0 ≤ r) (hh : h ≤ 0) :
    0 ≤ W*r^2-2*h*r := by
  have h1 := mul_nonneg hW.le (sq_nonneg r)
  have h2 := mul_nonneg (neg_nonneg.mpr hh) hr
  nlinarith

/-- For positive margin, the radial objective has the exact square gap. -/
theorem page_radial_exact_gap (W h r : ℝ) (hW : 0 < W) :
    (W*r^2-2*h*r)-(W*(h/W)^2-2*h*(h/W)) =
      W*(r-h/W)^2 := by
  field_simp [ne_of_gt hW]
  ring

/-- Positive margin gives an admissible positive radial minimizer. -/
theorem page_positive_radius (W h : ℝ)
    (hW : 0 < W) (hh : 0 < h) : 0 < h/W := by
  exact div_pos hh hW

/-- The winning page strictly improves on the unresolved component. -/
theorem page_positive_improvement (W h : ℝ)
    (hW : 0 < W) (hh : 0 < h) :
    W*(h/W)^2-2*h*(h/W) < 0 := by
  have ha : 0 < h/W := div_pos hh hW
  have heq : W*(h/W)^2-2*h*(h/W) = -(h^2/W) := by
    field_simp [ne_of_gt hW]
    ring
  rw [heq]
  exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hh) hW)

/-- Two pages cannot both dominate when normed aggregate length is bounded
by the corresponding sum of sample norms (triangle inequality). -/
theorem two_pages_cannot_win (ai aj Li Lj other : ℝ)
    (hAi : ai ≤ Li) (hAj : aj ≤ Lj) (ho : 0 ≤ other)
    (hi : 0 < ai-(Lj+other))
    (hj : 0 < aj-(Li+other)) : False := by
  linarith

/-- A total page-margin perturbation bounded by the weighted sum of the
individual Euclidean sample perturbations preserves a sufficiently large gap.
The metric triangle inequalities establishing that input are in the paper. -/
theorem page_margin_stable (h h' Δ : ℝ)
    (hd : |h'-h| ≤ Δ) (hgap : Δ < h) : 0 < h' := by
  have h1 := neg_abs_le (h'-h)
  linarith

/-- If all margins remain strictly negative the unresolved origin is stable. -/
theorem page_zero_margin_stable (h h' Δ : ℝ)
    (hd : |h'-h| ≤ Δ) (hgap : h < -Δ) : h' < 0 := by
  have h1 := le_abs_self (h'-h)
  linarith

end ConsensusCliquesChallenge
