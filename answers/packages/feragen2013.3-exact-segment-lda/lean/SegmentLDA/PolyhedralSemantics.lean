import SegmentLDA.Algebra

namespace SegmentLDA
open scoped BigOperators

/-- Binary cell selectors really select zero or one. -/
 theorem selector_binary (s : ℝ) : s * (s - 1) = 0 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> simp [h]

/-- A normalized family of binary selectors selects an actual listed cell. -/
 theorem selector_exists {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hb : ∀ i, s i * (s i - 1) = 0) (hs : ∑ i, s i = 1) :
    ∃ i, s i = 1 := by
  by_contra h
  push_neg at h
  have hz : ∀ i, s i = 0 := fun i => ((selector_binary (s i)).mp (hb i)).resolve_right (h i)
  have he : ∑ i, s i = 0 := Finset.sum_eq_zero (fun i _ => hz i)
  linarith

/-- Square-root length constraints and the polygon inequality give path soundness.
The source-space cell isometry substitutes its Euclidean squared norm here. -/
 theorem chain_length_lower_bound {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (n : ℕ) (lengths : ℕ → ℝ)
    (hnonneg : ∀ i < n, 0 ≤ lengths i)
    (hsquare : ∀ i < n, lengths i ^ 2 = dist (p i) (p (i+1)) ^ 2) :
    dist (p 0) (p n) ≤ ∑ i ∈ Finset.range n, lengths i := by
  apply dist_le_range_sum_of_dist_le n
  intro k hk
  have hp := hnonneg k hk
  have hq := hsquare k hk
  have hd := dist_nonneg (x := p k) (y := p (k+1))
  exact (sq_le_sq₀ hd hp).mp hq.symm.le

/-- This is the exact interface supplied by finite geodesic itineraries:
all chains are no shorter than the metric and one chain realizes it. -/
 theorem distance_graph_iff {X : Type*} (path : X → X → ℝ → Prop)
    (d : X → X → ℝ)
    (lower : ∀ a b r, path a b r → d a b ≤ r)
    (realized : ∀ a b, path a b (d a b)) (a b : X) (r : ℝ) :
    DistanceGraph path a b r ↔ r = d a b := by
  constructor
  · rintro ⟨hp,hm⟩
    exact le_antisymm (hm _ (realized a b)) (lower a b r hp)
  · rintro rfl
    exact ⟨realized a b, fun s hs => lower a b s hs⟩

/-- No local stationarity condition is substituted for the actual global
projection in the polynomial reduction. -/
 theorem projection_graph_iff {X : Type*} (path : X → X → ℝ → Prop)
    (d : X → X → ℝ)
    (lower : ∀ a b r, path a b r → d a b ≤ r)
    (realized : ∀ a b, path a b (d a b)) (a b x z : X) :
    ProjectionGraph path a b x z ↔ MetricProjection d a b x z := by
  have hd := distance_graph_iff path d lower realized
  constructor
  · rintro ⟨L,t,u,r,hL,ht,hu,hr,hs,hmin⟩
    have eL := (hd a b L).mp hL
    have et := (hd a z t).mp ht
    have eu := (hd z b u).mp hu
    have er := (hd x z r).mp hr
    rw [et, eu, eL] at hs
    rw [eL, er] at hmin
    refine ⟨hs, ?_⟩
    intro w hw
    by_contra h
    apply hmin
    exact ⟨w, d a w, d w b, d x w, (hd a w _).mpr rfl,
      (hd w b _).mpr rfl, (hd x w _).mpr rfl, hw, lt_of_not_ge h⟩
  · rintro ⟨hs,hmin⟩
    refine ⟨d a b, d a z, d z b, d x z, (hd a b _).mpr rfl,
      (hd a z _).mpr rfl, (hd z b _).mpr rfl, (hd x z _).mpr rfl, hs, ?_⟩
    rintro ⟨w,e,f,h,he,hf,hh,hw,hlen⟩
    have ee := (hd a w e).mp he
    have ef := (hd w b f).mp hf
    have eh := (hd x w h).mp hh
    subst e f h
    exact (not_lt_of_ge (hmin w hw)) hlen

/-- The degree-three score equation preserves the strict denominator convention. -/
 theorem strict_ratio_equation (N D r : ℝ) (hD : 0 < D) :
    r * D = N ↔ r = N / D := by
  exact (eq_div_iff (ne_of_gt hD)).symm

/-- Trimming to a smaller set containing the old projection preserves it. -/
 theorem projection_restriction {X : Type*} (d : X → X → ℝ)
    (S T : Set X) (x z : X) (hST : S ⊆ T) (hz : z ∈ S)
    (hmin : ∀ w ∈ T, d x z ≤ d x w) :
    z ∈ S ∧ ∀ w ∈ S, d x z ≤ d x w := by
  exact ⟨hz, fun w hw => hmin w (hST hw)⟩

/-- The compact PCA reduction uses an explicit residual bound; it does not
assume that projected observations remain inside the original data ball. -/
 theorem projected_sample_radius {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (o : X) (sample projected : ι → X) (R C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ i, dist o (sample i) ≤ R)
    (hloss : (∑ i, dist (sample i) (projected i) ^ 2) ≤ C ^ 2) :
    ∀ i, dist o (projected i) ≤ R + C := by
  intro i
  have hs : dist (sample i) (projected i) ^ 2 ≤
      ∑ j, dist (sample j) (projected j) ^ 2 :=
    Finset.single_le_sum (f := fun j => dist (sample j) (projected j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hn := dist_nonneg (x := sample i) (y := projected i)
  have hr : dist (sample i) (projected i) ≤ C :=
    (sq_le_sq₀ hn hC).mp (hs.trans hloss)
  exact (dist_triangle o (sample i) (projected i)).trans (add_le_add (hR i) hr)

/-- Compact minimization becomes global once low-loss candidates have
score-preserving representatives in the compact set. -/
 theorem compact_reduction_minimizer {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K)
    (baseline : X) (hbase : baseline ∈ K)
    (trim : ∀ x, f x ≤ f baseline → ∃ y ∈ K, f y = f x) :
    ∃ z ∈ K, ∀ x, f z ≤ f x := by
  obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn ⟨baseline,hbase⟩ hf
  have hmin : ∀ y ∈ K, f z ≤ f y := hm
  refine ⟨z,hz,?_⟩
  intro x
  by_cases hx : f x ≤ f baseline
  · obtain ⟨y,hy,he⟩ := trim x hx
    rw [← he]
    exact hmin y hy
  · exact (hmin baseline hbase).trans (le_of_lt (lt_of_not_ge hx))

/-- The first-order supremum query is exactly the usual least-upper-bound notion. -/
 theorem supremum_formula_iff (S : ℝ → Prop) (u : ℝ) :
    SupremumFormula S u ↔ IsLUB {r | S r} u := by
  constructor
  · rintro ⟨hupper,hnear⟩
    refine ⟨hupper,?_⟩
    intro b hb
    by_contra h
    have hbu : b < u := lt_of_not_ge h
    obtain ⟨r,hr,hrb⟩ := hnear (u-b) (sub_pos.mpr hbu)
    have hh := hb hr
    linarith
  · intro h
    refine ⟨h.1,?_⟩
    intro ε hε
    by_contra hnone
    push_neg at hnone
    have hu : u ≤ u-ε := h.2 hnone
    linarith

/-- These are the four exhaustive outputs used by the exact global algorithm.
Quantifier elimination decides their polynomial instances; it is not assumed here. -/
 theorem score_outcomes_exhaustive (S : ℝ → Prop) :
    EmptyScore S ∨ UnboundedScore S ∨ AttainedScore S ∨ UnattainedScore S := by
  classical
  by_cases hne : Set.Nonempty {r | S r}
  · by_cases hb : BddAbove {r | S r}
    · have hlu := isLUB_csSup hne hb
      have hsup := (supremum_formula_iff S (sSup {r | S r})).mpr hlu
      by_cases ha : S (sSup {r | S r})
      · exact Or.inr (Or.inr (Or.inl ⟨_,hsup,ha⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_,hsup,ha⟩))
    · right; left
      intro b
      by_contra h
      push_neg at h
      exact hb ⟨b,h⟩
  · left
    intro r hr
    exact hne ⟨r,hr⟩

 theorem supremum_unique (S : ℝ → Prop) (u v : ℝ)
    (hu : SupremumFormula S u) (hv : SupremumFormula S v) : u = v := by
  exact ((supremum_formula_iff S u).mp hu).unique ((supremum_formula_iff S v).mp hv)

 theorem attained_unattained_disjoint (S : ℝ → Prop)
    (ha : AttainedScore S) : ¬ UnattainedScore S := by
  rintro ⟨v,hv,hn⟩
  obtain ⟨u,hu,hs⟩ := ha
  have he := supremum_unique S u v hu hv
  exact hn (he ▸ hs)

 theorem finite_unbounded_disjoint (S : ℝ → Prop) (u : ℝ)
    (h : SupremumFormula S u) : ¬ UnboundedScore S := by
  intro hb
  obtain ⟨r,hr,hgt⟩ := hb u
  exact (not_lt_of_ge (h.1 r hr)) hgt

 theorem finite_nonempty (S : ℝ → Prop) (u : ℝ)
    (h : SupremumFormula S u) : ¬ EmptyScore S := by
  intro he
  obtain ⟨r,hr,_⟩ := h.2 1 (by norm_num)
  exact he r hr

end SegmentLDA
