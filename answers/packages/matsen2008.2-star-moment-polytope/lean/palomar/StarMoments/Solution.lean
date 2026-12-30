module

public import StarMoments.Adjacency
public import StarMoments.Faces
public import StarMoments.Irredundant
public import StarMoments.Packing
public import StarMoments.Marginals
public import StarMoments.FacetGrowth
public import StarMoments.SiteMinimum
public import StarMoments.AllSites
public import StarMoments.Midpoints
public import StarMoments.CentralGrowth

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace StarMomentsChallenge
open StarMoments
open scoped BigOperators
open scoped Classical

theorem character_orthogonal {n : ℕ} (A B : Finset (Fin n)) :
    (∑ z : Fin n → Bool, character A z * character B z) =
      if A = B then (2 : ℝ) ^ n else 0 := by
  exact StarMoments.character_orthogonal A B

theorem reconstruct {n : ℕ}
    (p : Table n) (z : Site n) :
    (∑ A, fourier p A * character A z) / (2:ℝ)^n = p z := by
  exact StarMoments.reconstruct p z

theorem fourier_marginal {n k : ℕ} (f : Fin k ↪ Fin n)
    (p : (Fin n → Bool) → ℝ) (A : Finset (Fin k)) :
    fourier (marginal f p) A = restrictProfile f (fourier p) A := by
  exact StarMoments.fourier_marginal f p A

theorem site_transform {n : ℕ}
    (θ : Fin n → ℝ) (A : Subsets n) :
    fourier (starTable θ) A = if Even A.card then ∏ i ∈ A, θ i else 0 := by
  exact StarMoments.site_transform θ A

theorem bernoulli_table {n : ℕ}
    (θ : Fin n → ℝ) :
    fourier (starTable θ) = endpointSum (bernoulli θ) := by
  exact StarMoments.bernoulli_table θ

theorem closed_law {n : ℕ}
    {p : Table n} (hp : closedCFN p) : law p := by
  exact StarMoments.closed_law hp

theorem closed_iff_star {n : ℕ}
    (p : Table n) : closedCFN p ↔ InStar n (fourier p) := by
  exact StarMoments.closed_iff_star p

theorem inverse_upper {n : ℕ}
    (w : Profile n) : inverse (upper w) = w := by
  exact StarMoments.inverse_upper w

theorem upper_inverse {n : ℕ}
    (q : Profile n) : upper (inverse q) = q := by
  exact StarMoments.upper_inverse q

theorem star_completion {n : ℕ}
    (q : Profile n) :
    InStar n q ↔ normalized q ∧ adjustable ((oddList n).map column) (inverse q) := by
  exact StarMoments.star_completion q

theorem feasible_shift {ι : Type} [Fintype ι]
    {R : Finset (ι → ℝ)} {g f : ι → ℝ}
    (h : passes (joinRows g R) f) :
    ∃ t : ℝ, passes R (fun i => f i + t * g i) := by
  exact StarMoments.feasible_shift h

theorem rows_spec {ι : Type} [Fintype ι]
    (l : List (ι → ℝ)) :
    (∀ p, p ∈ rows l ↔ elementary l p) ∧
      ∀ f, passes (rows l) f ↔ adjustable l f := by
  exact StarMoments.rows_spec l

theorem surviving_pair {ι : Type} [Fintype ι] {l : List (ι → ℝ)} {a b g : ι → ℝ}
    (ha : a ∈ rows l) (hb : b ∈ rows l)
    (hpa : 0 < pair a g) (hpb : pair b g < 0) :
    blend g a b ∈ rows (g :: l) ↔ neighbors l a b := by
  exact StarMoments.surviving_pair ha hb hpa hpb

theorem next_rows {ι : Type} [Fintype ι]
    (g : ι → ℝ) (l : List (ι → ℝ)) (p : ι → ℝ) :
    p ∈ rows (g :: l) ↔ (p ∈ rows l ∧ pair p g = 0) ∨
      ∃ a ∈ rows l, 0 < pair a g ∧ ∃ b ∈ rows l, pair b g < 0 ∧
        neighbors l a b ∧ blend g a b = p := by
  exact StarMoments.next_rows g l p

theorem balanced_odd {n : ℕ}
    (p : Profile n) :
    balanced ((oddList n).map column) p ↔ (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      ∀ A : Subsets n, ¬ Even A.card → (∑ S ∈ A.powerset, phase S * p S) = 0 := by
  exact StarMoments.balanced_odd p

theorem full_rows_iff {n : ℕ}
    (p : Profile n) :
    p ∈ fullRows n ↔ balanced ((oddList n).map column) p ∧
      ∀ q, balanced ((oddList n).map column) q → ¬active q ⊂ active p := by
  exact StarMoments.full_rows_iff p

theorem full_iff_halfspaces {n : ℕ}
    (q : Profile n) :
    InStar n q ↔ fullHalfspaces q := by
  exact StarMoments.full_iff_halfspaces q

theorem score_endpoints {n : ℕ}
    {p : Profile n} (hp : p ∈ fullRows n) (w : Profile n) :
    score p (endpointSum w) = pair p w := by
  exact StarMoments.score_endpoints hp w

theorem closed_iff_halfspaces {n : ℕ}
    (p : Table n) :
    closedCFN p ↔ fullHalfspaces (fourier p) := by
  exact StarMoments.closed_iff_halfspaces p

theorem facet_iff {n : ℕ}
    (c : Profile n) :
    facet c ↔ ∃ p ∈ fullRows n, ∃ t : ℝ, 0 < t ∧ ∀ S, values c S = t * p S := by
  exact StarMoments.facet_iff c

theorem normal_facet {n : ℕ}
    {p : Profile n} (hp : p ∈ fullRows n) : facet (normal p) := by
  exact StarMoments.normal_facet hp

theorem facet_form {n : ℕ}
    {c : Profile n} (hc : facet c) :
    ∃ p ∈ fullRows n, ∃ t : ℝ, 0 < t ∧ ∀ q : Profile n, normalized q →
      pair c q = t * score p q := by
  exact StarMoments.facet_form hc

theorem outside_normalized {n k m : ℕ} (f : Locations k m ↪ Fin n) (a : Choices k m)
    (hk : 0 < k) (hm : 0 < m) :
    normalized (outsidePoint f a) := by
  exact StarMoments.outside_normalized f a hk hm

theorem outside_not_star {n k m : ℕ} (f : Locations k m ↪ Fin n) (a : Choices k m)
    (hk : 0 < k) (hm : 0 < m) :
    ¬ InStar n (outsidePoint f a) := by
  exact StarMoments.outside_not_star f a hk hm

theorem average_star {n k m : ℕ}
    (f : Locations k m ↪ Fin n) (hk : 0 < k) (hm : 0 < m)
    (a b : Choices k m) (h : a ≠ b) :
    InStar n (meanProfile (outsidePoint f a) (outsidePoint f b)) := by
  exact StarMoments.average_star f hk hm a b h

theorem rejection_count {n k m : ℕ}
    {T : Type} [Fintype T] (hk : 0 < k) (hm : 0 < m)
    (hn : 2*k + m ≤ n) (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    2 ^ (k*m) ≤ Fintype.card T := by
  exact StarMoments.rejection_count hk hm hn P hdesc hconv

theorem halfspace_count {n k m : ℕ}
    {T : Type} [Fintype T] (hk : 0 < k) (hm : 0 < m)
    (hn : 2*k + m ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ (k*m) ≤ Fintype.card T := by
  exact StarMoments.halfspace_count hk hm hn c b hdesc

theorem rows_lower_bound {n k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hn : 2*k + m ≤ n) :
    2 ^ (k*m) ≤ (fullRows n).card := by
  exact StarMoments.rows_lower_bound hk hm hn

theorem rows_upper_bound (n : ℕ) : (fullRows n).card ≤ 2 ^ (2 ^ n) := by
  exact StarMoments.rows_upper_bound n

theorem irredundant {n : ℕ}
    (hn : 3 ≤ n) {p : Profile n} (hp : p ∈ fullRows n) :
    (∃ q : Profile n, InStar n q ∧ score p q = 0 ∧
      ∀ r ∈ fullRows n, r ≠ p → 0 < score r q) ∧
    (∃ q : Profile n, normalized q ∧ score p q < 0 ∧
      ∀ r ∈ fullRows n, r ≠ p → 0 < score r q) := by
  exact StarMoments.irredundant hn hp

theorem bad_pattern {n k m : ℕ}
    {f : Locations (k+1) m ↪ Fin n} {a : Choices (k+1) m}
    (hm : 0 < m) (hz : ¬ ∀ z, 0 < outsideTable f a z) :
    ∃ u : Fin k → Bool, ∃ v : Fin m → Bool, a = signedPattern u v := by
  exact StarMoments.bad_pattern hm hz

theorem positive_count {n k m : ℕ}
    {T : Type} [Fintype T] (hm : 0 < m) (hn : 2*(k+1) + m ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ ((k+1)*m) ≤ Fintype.card T + 2 ^ (k + m) := by
  exact StarMoments.positive_count hm hn c b hdesc

theorem packing_exponent_le {n k m : ℕ}
    (hn : 2*k + m ≤ n) : k*m ≤ n^2/8 := by
  exact StarMoments.packing_exponent_le hn

theorem packing_exponent {n : ℕ}
    (hn : 3 ≤ n) :
    0 < (n+2)/4 ∧ 0 < n - 2*((n+2)/4) ∧
    2*((n+2)/4) + (n - 2*((n+2)/4)) = n ∧
    (n+2)/4 * (n - 2*((n+2)/4)) = n^2/8 := by
  exact StarMoments.packing_exponent hn

theorem rejection_floor {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, normalized q → normalized r →
      ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    2 ^ (n^2/8) ≤ Fintype.card T := by
  exact StarMoments.rejection_floor hn P hdesc hconv

theorem halfspace_floor {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ (n^2/8) ≤ Fintype.card T := by
  exact StarMoments.halfspace_floor hn c b hdesc

theorem rows_floor {n : ℕ}
    (hn : 3 ≤ n) :
    2 ^ (n^2/8) ≤ (fullRows n).card := by
  exact StarMoments.rows_floor hn

theorem positive_floor {n : ℕ}
    {T : Type} [Fintype T] (hn : 6 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ (n^2/8 - 1) ≤ Fintype.card T := by
  exact StarMoments.positive_floor hn c b hdesc

theorem monochromatic_weight {n : ℕ}
    (z : Site n) (S : Subsets n) (hm : monochromatic z S) :
    1 / (2:ℝ)^n ≤ starTable (endpoint S) z := by
  exact StarMoments.monochromatic_weight z S hm

theorem site_support {n : ℕ}
    (z : Site n) (S : Subsets n) :
    0 < starTable (endpoint S) z ↔ monochromatic z S := by
  exact StarMoments.site_support z S

theorem site_row_unique {n : ℕ}
    {z : Site n} (hz : nonconstantSite z)
    {q : Profile n} (hq : balanced ((oddList n).map column) q)
    (hs : active q ⊆ active (siteRow z)) : q = siteRow z := by
  exact StarMoments.site_row_unique hz hq hs

theorem site_row_mem {n : ℕ}
    (z : Site n) (hz : nonconstantSite z) : siteRow z ∈ fullRows n := by
  exact StarMoments.site_row_mem z hz

theorem automatic_rows_iff {n : ℕ}
    (hn : 3 ≤ n) (p : Profile n) :
    p ∈ automaticRows n ↔ ∃ z : Site n, nonconstantSite z ∧ p = siteRow z := by
  exact StarMoments.automatic_rows_iff hn p

theorem automatic_site_score {n : ℕ}
    (z : Site n) (hz : nonconstantSite z) (t : Table n)
    (ht : normalized (fourier t)) :
    (∑ S, starTable (endpoint S) z) * score (siteRow z) (fourier t) = t z := by
  exact StarMoments.automatic_site_score z hz t ht

theorem automatic_rows_card {n : ℕ}
    (hn : 3 ≤ n) :
    (automaticRows n).card = 2^(n-1) - 1 := by
  exact StarMoments.automatic_rows_card hn

theorem positive_rows_card {n : ℕ}
    (hn : 3 ≤ n) :
    (positiveRows n).card + (2^(n-1) - 1) = (fullRows n).card := by
  exact StarMoments.positive_rows_card hn

theorem positive_site_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) :
    (positiveRows n).card ≤ (Finset.univ \ tightTests c b).card := by
  exact StarMoments.positive_site_count hn c b hdesc

theorem full_profile_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    (fullRows n).card ≤ Fintype.card T := by
  exact StarMoments.full_profile_count hn c b hdesc

theorem through_origin_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    ((fullRows n).filter (fun p => p ∅ = 0)).card ≤ Fintype.card T := by
  exact StarMoments.through_origin_count hn c b hdesc

theorem through_profile_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    ((fullRows n).filter (fun p => p ∅ = 0)).card ≤ Fintype.card T := by
  exact StarMoments.through_profile_count hn c b hdesc

theorem positive_site_iff {n : ℕ}
    (hn : 3 ≤ n) (t : Table n)
    (ht : ∀ z, 0 < t z) (h : normalized (fourier t)) :
    closedCFN t ↔ ∀ r ∈ positiveRows n, 0 ≤ pair (siteNormal r) t := by
  exact StarMoments.positive_site_iff hn t ht h

theorem normalized_site_minimum {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) :
    (∃ c : T → Table n, ∃ b : T → ℝ,
      ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
        (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) ↔
      (fullRows n).card ≤ Fintype.card T + (2^(n-1) - 1) := by
  exact StarMoments.normalized_site_minimum hn

theorem tight_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2^(n-1) + 1 ≤ (tightTests c b).card := by
  exact StarMoments.tight_count hn c b hdesc

theorem all_site_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    (fullRows n).card + 2 ≤ Fintype.card T := by
  exact StarMoments.all_site_count hn c b hdesc

theorem all_site_minimum {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) :
    (∃ c : T → Table n, ∃ b : T → ℝ,
      ∀ t : Table n, (∀ z, 0 < t z) → (∑ z, t z) = 1 →
        (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) ↔
      (fullRows n).card + 2 ≤ Fintype.card T := by
  exact StarMoments.all_site_minimum hn

theorem common_profiles {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ u : ↥(fullRows n) → Profile n,
      (∀ p, normalized (endpointSum (u p)) ∧ ¬ InStar n (endpointSum (u p))) ∧
      (∀ p q, p ≠ q → InStar n (meanProfile (endpointSum (u p)) (endpointSum (u q)))) ∧
      ∀ p : ↥(fullRows n), p.val ∈ positiveRows n →
        ∀ z, 0 < ∑ S, u p S * starTable (endpoint S) z := by
  exact StarMoments.common_profiles hn

theorem midpoint_profiles {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    (fullRows n).card ≤ Fintype.card T := by
  exact StarMoments.midpoint_profiles hn P hdesc hconv

theorem midpoint_positive {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (P : T → Table n → Prop)
    (hdesc : ∀ t, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, P j t))
    (hconv : ∀ j t v, ¬ P j t → ¬ P j v → ¬ P j (fun z => (t z + v z)/2)) :
    (positiveRows n).card ≤ Fintype.card T := by
  exact StarMoments.midpoint_positive hn P hdesc hconv

theorem force_step {n : ℕ}
    {q : Profile n} (h0 : ∀ X, 0 ≤ q X) (hq : parityRows q)
    {B Y : Subsets n} (ho : ¬ Even B.card)
    (hs : ∀ X ⊆ B, 0 < q X →
      X.card + 3 = B.card ∨ X.card + 2 = B.card ∨ X = Y)
    (hh : ∃ X ⊆ B, 0 < q X ∧ X.card + 3 = B.card) : 0 < q Y := by
  exact StarMoments.force_step h0 hq ho hs hh

theorem terminal_layer {n : ℕ} {R U : Subsets n} {k : ℕ}
    (hu : Disjoint R U) (he : Even (R.card+k))
    (a : Subsets n → Fin n) (ha : ∀ T, a T ∈ R) :
    tipLayer R U (k+3) a (lastRow R U (k+3) a) := by
  exact StarMoments.terminal_layer hu he a ha

theorem attach_layer {n : ℕ} {R U : Subsets n} {k : ℕ}
    {a : Subsets n → Fin n} {p : Profile n}
    (hu : Disjoint R U) (he : Even (R.card+k)) (ht : tipLayer R U (k+3) a p) :
    baseLayer R U k (attach R U k p) := by
  exact StarMoments.attach_layer hu he ht

theorem lift_layer {n : ℕ} {R U : Subsets n} {k : ℕ} {p q : Profile n} {a : Subsets n → Fin n}
    (hu : Disjoint R U) (he : Even (R.card+k))
    (ha : ∀ T, a T ∈ R) (h : tipLayer R U (k+3) a p)
    (h0 : ∀ X, 0 ≤ q X) (hq : parityRows q)
    (hs : supportedOn (R ∪ U) q (attach R U k p)) (hh : hitsLayer R U k q) :
    ∀ T ∈ U.powersetCard (k+3), 0 < q (R.erase (a T) ∪ T) := by
  exact StarMoments.lift_layer hu he ha h h0 hq hs hh

theorem descend_support {n : ℕ} {R U : Subsets n} {k : ℕ} {p q : Profile n}
    {j : Fin n} (hu : Disjoint R U) (hj : j ∈ R)
    (hs : supportedOn (R ∪ U) q (attach R U k p)) :
    supportedOn (R.erase j ∪ U) q p := by
  exact StarMoments.descend_support hu hj hs

theorem row_family {n : ℕ} {R U C : Subsets n} {k : ℕ}
    (l : ℕ) (hu : Disjoint R U) (he : Even (R.card+k))
    (hc : C ⊆ R) (hd : C.card + l ≤ R.card) :
    ∃ p, distinguishes R U C k (k+3*(l+1)) p := by
  exact StarMoments.row_family l hu he hc hd

theorem row_at {n : ℕ}
    {p : Profile n} {S : Subsets n}
    (h : balanced ((oddList n).map column) p) (hs : 0 < p S) :
    ∃ q ∈ fullRows n, active q ⊆ active p ∧ 0 < q S := by
  exact StarMoments.row_at h hs

theorem subset_row_count {n : ℕ}
    (s l : ℕ) (hs : Even s) (hl : l < s) (hn : s ≤ n) :
    (s-l) ^ ((n-s).choose (3*(l+1))) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  exact StarMoments.subset_row_count s l hs hl hn

theorem central_bound (d : ℕ) :
    2^(6*d) / (6*d+1) ≤ (6*d).choose (3*d) := by
  exact StarMoments.central_bound d

theorem double_exponential_rows {n : ℕ}
    (d : ℕ) (hd : 0 < d) (hn : 7*d+2 ≤ n) :
    2 ^ ((6*d).choose (3*d)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  exact StarMoments.double_exponential_rows d hd hn

theorem double_exponential_profile_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 7*d+2 ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ ((6*d).choose (3*d)) ≤ Fintype.card T := by
  exact StarMoments.double_exponential_profile_count d hd hn c b hdesc

theorem double_exponential_positive_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 7*d+2 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ ((6*d).choose (3*d)) ≤ Fintype.card T := by
  exact StarMoments.double_exponential_positive_count d hd hn c b hdesc

theorem oscillating_scalar : ∃ p, oscillating p := by
  exact StarMoments.oscillating_scalar

theorem radial_parity {n : ℕ} {R : Subsets n}
    {s : ℕ → ℝ} (he : Even R.card)
    (hs : ∀ t, ¬ Even t → oddBalance s t) : parityRows (radial R s) := by
  exact StarMoments.radial_parity he hs

theorem shell_balance_core {n : ℕ}
    {R T : Subsets n} {q : Profile n} (he : Even R.card)
    (hd : Disjoint R T) (hs : ∀ X ⊆ R ∪ T, ¬ R ⊆ X → q X = 0)
    (hq : parityRows q) (k : ℕ) (hk : k ≤ T.card) (ho : ¬ Even k) :
    oddBalance (shellMean T (fun X => q (R ∪ X))) k := by
  exact StarMoments.shell_balance_core he hd hs hq k hk ho

theorem forced_shells {s w : ℕ → ℝ} (hs : oscillating s) {K : ℕ} (hk : ¬ Even K)
    (hw : ∀ k ≤ K, ¬ Even k → oddBalance w k)
    (hz : ∀ j ≤ K, s j = 0 → w j = 0) :
    ∀ i ≤ K, w i = w 0 * s i := by
  exact StarMoments.forced_shells hs hk hw hz

theorem marked_layer {n : ℕ} {R : Subsets n} {s : ℕ → ℝ} {a : Subsets n → Fin n}
    (hr : Even R.card) (hs : oscillating s)
    (j : ℕ) (ha : ∀ T, a T ∈ R) : baseLayer R Rᶜ 0 (marked R s (4*j+2) a) := by
  exact StarMoments.marked_layer hr hs j ha

theorem marked_family {n : ℕ} {R : Subsets n} {s : ℕ → ℝ}
    (hr : Even R.card) (hs : oscillating s)
    (j : ℕ) : distinguishes R Rᶜ R 0 (4*j+3) (marked R s (4*j+2)) := by
  exact StarMoments.marked_family hr hs j

theorem marked_row_count {n : ℕ}
    (s j : ℕ) (hs : Even s) (hp : 0 < s) (hn : s ≤ n) :
    s ^ ((n-s).choose (4*j+3)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  exact StarMoments.marked_row_count s j hs hp hn

theorem central_marked {n : ℕ}
    (d : ℕ) (hd : 0 < d) (hn : 8*d ≤ n) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  exact StarMoments.central_marked d hd hn

theorem central_marked_estimate (d : ℕ) (hd : 0 < d) :
    2^(8*d-2) ≤ (8*d-1) * (8*d-2).choose (4*d-1) := by
  exact StarMoments.central_marked_estimate d hd

theorem central_profile_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 8*d ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ Fintype.card T := by
  exact StarMoments.central_profile_count d hd hn c b hdesc

theorem central_symmetric_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 8*d ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ Fintype.card T := by
  exact StarMoments.central_symmetric_count d hd hn c b hdesc

theorem projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    InProjection n X Y ↔ Halfspaces n X Y := by
  exact StarMoments.projection_iff_halfspaces hn X Y

theorem halfspaces_certificate {n : ℕ} (hn : 4 ≤ n) {X Y : ℝ}
    (h : Halfspaces n X Y) : Nonempty (FanCertificate n X Y) := by
  exact StarMoments.halfspaces_certificate hn h

theorem certificate_projection {n : ℕ} {X Y : ℝ}
    (c : FanCertificate n X Y) : InProjection n X Y := by
  exact StarMoments.certificate_projection c

theorem full_projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    (∃ q : Finset (Fin n) → ℝ, InStar n q ∧
      X = 2 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, q A ∧
      Y = 24 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, q A) ↔
      Halfspaces n X Y := by
  exact StarMoments.full_projection_iff_halfspaces hn X Y

theorem normalized_four (x y : ℝ) :
    NormalizedProjection 4 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧ 2 * x - 1 ≤ y := by
  exact StarMoments.normalized_four x y

theorem normalized_five (x y : ℝ) :
    NormalizedProjection 5 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧
      (2 / 3 : ℝ) * x - 1 / 5 ≤ y ∧ 2 * x - 1 ≤ y := by
  exact StarMoments.normalized_five x y

theorem robust_nonmembership {n : ℕ} (hn : 4 ≤ n)
    (X Y X' Y' eX eY : ℝ)
    (hX : |X' - X| ≤ eX) (hY : |Y' - Y| ≤ eY)
    (hgap : 4 * eX + eY < 4 * X - Y - 24) :
    ¬ InProjection n X' Y' := by
  exact StarMoments.robust_nonmembership hn X Y X' Y' eX eY hX hY hgap

theorem flat_star_of_threshold {n : ℕ} (hn : 3 ≤ n) (x : ℝ)
    (hx : 0 ≤ x) (hbound : pairCount n * x ≤ 6) : InStar n (flatProfile x) := by
  exact StarMoments.flat_star_of_threshold hn x hx hbound

theorem full_flat_iff {n : ℕ} (hn : 4 ≤ n) (x : ℝ) :
    InStar n (flatProfile x) ↔ 0 ≤ x ∧ pairCount n * x ≤ 6 := by
  exact StarMoments.full_flat_iff hn x

theorem degree_two_fourier (n : ℕ) (x : ℝ) (A : Finset (Fin n)) :
    fourier (degreeTwoDensity n x) A = flatProfile x A := by
  exact StarMoments.degree_two_fourier n x A

theorem degree_two_density_formula (n : ℕ) (x : ℝ) (z : Fin n → Bool) :
    degreeTwoDensity n x z =
      densityNumerator n x (∑ i : Fin n, realSign (z i)) / (2 : ℝ)^n := by
  exact StarMoments.degree_two_density_formula n x z

theorem five_mass_probability :
    (∀ z : Fin 5 → Bool, 0 < fiveMass z) ∧
      (∑ z : Fin 5 → Bool, fiveMass z) = 1 := by
  exact StarMoments.five_mass_probability

theorem five_moments_exact :
    ∀ A : Finset (Fin 5), fiveMoment A =
      if A = ∅ then 1 else if A.card = 2 then 2 / 5 else 0 := by
  exact StarMoments.five_moments_exact

theorem quintet_mass (z : Site 5) :
    degreeTwoDensity 5 (2/5) z = (fiveMass z : ℝ) := by
  exact StarMoments.quintet_mass z

theorem quintet_four_marginal_star : InStar 4 (flatProfile (2 / 5 : ℝ)) := by
  exact StarMoments.quintet_four_marginal_star

theorem quintet_full_not_star : ¬ InStar 5 (flatProfile (2 / 5 : ℝ)) := by
  exact StarMoments.quintet_full_not_star

theorem every_proper_marginal_obstruction {n : ℕ} (hn : 6 ≤ n) :
    (∀ z : Fin n → Bool, 0 < degreeTwoDensity n (hiddenParameter n) z) ∧
    (∑ z : Fin n → Bool, degreeTwoDensity n (hiddenParameter n) z) = 1 ∧
    (∀ k : ℕ, k < n → ∀ f : Fin k ↪ Fin n,
      InStar k (fourier (marginal f (degreeTwoDensity n (hiddenParameter n))))) ∧
    ¬ InStar n (fourier (degreeTwoDensity n (hiddenParameter n))) := by
  exact StarMoments.every_proper_marginal_obstruction hn

theorem closed_obstruction {n : ℕ} (hn : 5 ≤ n) :
    (∀ z, 0 < obstruction n z) ∧ (∑ z, obstruction n z) = 1 ∧
    (∀ k : ℕ, k < n → ∀ f : Fin k ↪ Fin n, closedCFN (marginal f (obstruction n))) ∧
    ¬ closedCFN (obstruction n) := by
  exact StarMoments.closed_obstruction hn

end StarMomentsChallenge
