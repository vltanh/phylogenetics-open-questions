module

public import StarMoments.WitnessDefs
public import StarMoments.LayerDefs
public import StarMoments.PositiveDefs
public import StarMoments.RadialDefs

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
  sorry

theorem reconstruct {n : ℕ}
    (p : Table n) (z : Site n) :
    (∑ A, fourier p A * character A z) / (2:ℝ)^n = p z := by
  sorry

theorem fourier_marginal {n k : ℕ} (f : Fin k ↪ Fin n)
    (p : (Fin n → Bool) → ℝ) (A : Finset (Fin k)) :
    fourier (marginal f p) A = restrictProfile f (fourier p) A := by
  sorry

theorem site_transform {n : ℕ}
    (θ : Fin n → ℝ) (A : Subsets n) :
    fourier (starTable θ) A = if Even A.card then ∏ i ∈ A, θ i else 0 := by
  sorry

theorem bernoulli_table {n : ℕ}
    (θ : Fin n → ℝ) :
    fourier (starTable θ) = endpointSum (bernoulli θ) := by
  sorry

theorem closed_law {n : ℕ}
    {p : Table n} (hp : closedCFN p) : law p := by
  sorry

theorem closed_iff_star {n : ℕ}
    (p : Table n) : closedCFN p ↔ InStar n (fourier p) := by
  sorry

theorem inverse_upper {n : ℕ}
    (w : Profile n) : inverse (upper w) = w := by
  sorry

theorem upper_inverse {n : ℕ}
    (q : Profile n) : upper (inverse q) = q := by
  sorry

theorem star_completion {n : ℕ}
    (q : Profile n) :
    InStar n q ↔ normalized q ∧ adjustable ((oddList n).map column) (inverse q) := by
  sorry

theorem feasible_shift {ι : Type} [Fintype ι]
    {R : Finset (ι → ℝ)} {g f : ι → ℝ}
    (h : passes (joinRows g R) f) :
    ∃ t : ℝ, passes R (fun i => f i + t * g i) := by
  sorry

theorem rows_spec {ι : Type} [Fintype ι]
    (l : List (ι → ℝ)) :
    (∀ p, p ∈ rows l ↔ elementary l p) ∧
      ∀ f, passes (rows l) f ↔ adjustable l f := by
  sorry

theorem surviving_pair {ι : Type} [Fintype ι] {l : List (ι → ℝ)} {a b g : ι → ℝ}
    (ha : a ∈ rows l) (hb : b ∈ rows l)
    (hpa : 0 < pair a g) (hpb : pair b g < 0) :
    blend g a b ∈ rows (g :: l) ↔ neighbors l a b := by
  sorry

theorem next_rows {ι : Type} [Fintype ι]
    (g : ι → ℝ) (l : List (ι → ℝ)) (p : ι → ℝ) :
    p ∈ rows (g :: l) ↔ (p ∈ rows l ∧ pair p g = 0) ∨
      ∃ a ∈ rows l, 0 < pair a g ∧ ∃ b ∈ rows l, pair b g < 0 ∧
        neighbors l a b ∧ blend g a b = p := by
  sorry

theorem balanced_odd {n : ℕ}
    (p : Profile n) :
    balanced ((oddList n).map column) p ↔ (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      ∀ A : Subsets n, ¬ Even A.card → (∑ S ∈ A.powerset, phase S * p S) = 0 := by
  sorry

theorem full_rows_iff {n : ℕ}
    (p : Profile n) :
    p ∈ fullRows n ↔ balanced ((oddList n).map column) p ∧
      ∀ q, balanced ((oddList n).map column) q → ¬active q ⊂ active p := by
  sorry

theorem full_iff_halfspaces {n : ℕ}
    (q : Profile n) :
    InStar n q ↔ fullHalfspaces q := by
  sorry

theorem score_endpoints {n : ℕ}
    {p : Profile n} (hp : p ∈ fullRows n) (w : Profile n) :
    score p (endpointSum w) = pair p w := by
  sorry

theorem closed_iff_halfspaces {n : ℕ}
    (p : Table n) :
    closedCFN p ↔ fullHalfspaces (fourier p) := by
  sorry

theorem facet_iff {n : ℕ}
    (c : Profile n) :
    facet c ↔ ∃ p ∈ fullRows n, ∃ t : ℝ, 0 < t ∧ ∀ S, values c S = t * p S := by
  sorry

theorem normal_facet {n : ℕ}
    {p : Profile n} (hp : p ∈ fullRows n) : facet (normal p) := by
  sorry

theorem facet_form {n : ℕ}
    {c : Profile n} (hc : facet c) :
    ∃ p ∈ fullRows n, ∃ t : ℝ, 0 < t ∧ ∀ q : Profile n, normalized q →
      pair c q = t * score p q := by
  sorry

theorem outside_normalized {n k m : ℕ} (f : Locations k m ↪ Fin n) (a : Choices k m)
    (hk : 0 < k) (hm : 0 < m) :
    normalized (outsidePoint f a) := by
  sorry

theorem outside_not_star {n k m : ℕ} (f : Locations k m ↪ Fin n) (a : Choices k m)
    (hk : 0 < k) (hm : 0 < m) :
    ¬ InStar n (outsidePoint f a) := by
  sorry

theorem average_star {n k m : ℕ}
    (f : Locations k m ↪ Fin n) (hk : 0 < k) (hm : 0 < m)
    (a b : Choices k m) (h : a ≠ b) :
    InStar n (meanProfile (outsidePoint f a) (outsidePoint f b)) := by
  sorry

theorem rejection_count {n k m : ℕ}
    {T : Type} [Fintype T] (hk : 0 < k) (hm : 0 < m)
    (hn : 2*k + m ≤ n) (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    2 ^ (k*m) ≤ Fintype.card T := by
  sorry

theorem halfspace_count {n k m : ℕ}
    {T : Type} [Fintype T] (hk : 0 < k) (hm : 0 < m)
    (hn : 2*k + m ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ (k*m) ≤ Fintype.card T := by
  sorry

theorem rows_lower_bound {n k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) (hn : 2*k + m ≤ n) :
    2 ^ (k*m) ≤ (fullRows n).card := by
  sorry

theorem rows_upper_bound (n : ℕ) : (fullRows n).card ≤ 2 ^ (2 ^ n) := by
  sorry

theorem irredundant {n : ℕ}
    (hn : 3 ≤ n) {p : Profile n} (hp : p ∈ fullRows n) :
    (∃ q : Profile n, InStar n q ∧ score p q = 0 ∧
      ∀ r ∈ fullRows n, r ≠ p → 0 < score r q) ∧
    (∃ q : Profile n, normalized q ∧ score p q < 0 ∧
      ∀ r ∈ fullRows n, r ≠ p → 0 < score r q) := by
  sorry

theorem bad_pattern {n k m : ℕ}
    {f : Locations (k+1) m ↪ Fin n} {a : Choices (k+1) m}
    (hm : 0 < m) (hz : ¬ ∀ z, 0 < outsideTable f a z) :
    ∃ u : Fin k → Bool, ∃ v : Fin m → Bool, a = signedPattern u v := by
  sorry

theorem positive_count {n k m : ℕ}
    {T : Type} [Fintype T] (hm : 0 < m) (hn : 2*(k+1) + m ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ ((k+1)*m) ≤ Fintype.card T + 2 ^ (k + m) := by
  sorry

theorem packing_exponent_le {n k m : ℕ}
    (hn : 2*k + m ≤ n) : k*m ≤ n^2/8 := by
  sorry

theorem packing_exponent {n : ℕ}
    (hn : 3 ≤ n) :
    0 < (n+2)/4 ∧ 0 < n - 2*((n+2)/4) ∧
    2*((n+2)/4) + (n - 2*((n+2)/4)) = n ∧
    (n+2)/4 * (n - 2*((n+2)/4)) = n^2/8 := by
  sorry

theorem rejection_floor {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, normalized q → normalized r →
      ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    2 ^ (n^2/8) ≤ Fintype.card T := by
  sorry

theorem halfspace_floor {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ (n^2/8) ≤ Fintype.card T := by
  sorry

theorem rows_floor {n : ℕ}
    (hn : 3 ≤ n) :
    2 ^ (n^2/8) ≤ (fullRows n).card := by
  sorry

theorem positive_floor {n : ℕ}
    {T : Type} [Fintype T] (hn : 6 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ (n^2/8 - 1) ≤ Fintype.card T := by
  sorry

theorem monochromatic_weight {n : ℕ}
    (z : Site n) (S : Subsets n) (hm : monochromatic z S) :
    1 / (2:ℝ)^n ≤ starTable (endpoint S) z := by
  sorry

theorem site_support {n : ℕ}
    (z : Site n) (S : Subsets n) :
    0 < starTable (endpoint S) z ↔ monochromatic z S := by
  sorry

theorem site_row_unique {n : ℕ}
    {z : Site n} (hz : nonconstantSite z)
    {q : Profile n} (hq : balanced ((oddList n).map column) q)
    (hs : active q ⊆ active (siteRow z)) : q = siteRow z := by
  sorry

theorem site_row_mem {n : ℕ}
    (z : Site n) (hz : nonconstantSite z) : siteRow z ∈ fullRows n := by
  sorry

theorem automatic_rows_iff {n : ℕ}
    (hn : 3 ≤ n) (p : Profile n) :
    p ∈ automaticRows n ↔ ∃ z : Site n, nonconstantSite z ∧ p = siteRow z := by
  sorry

theorem automatic_site_score {n : ℕ}
    (z : Site n) (hz : nonconstantSite z) (t : Table n)
    (ht : normalized (fourier t)) :
    (∑ S, starTable (endpoint S) z) * score (siteRow z) (fourier t) = t z := by
  sorry

theorem automatic_rows_card {n : ℕ}
    (hn : 3 ≤ n) :
    (automaticRows n).card = 2^(n-1) - 1 := by
  sorry

theorem positive_rows_card {n : ℕ}
    (hn : 3 ≤ n) :
    (positiveRows n).card + (2^(n-1) - 1) = (fullRows n).card := by
  sorry

theorem positive_site_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) :
    (positiveRows n).card ≤ (Finset.univ \ tightTests c b).card := by
  sorry

theorem full_profile_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    (fullRows n).card ≤ Fintype.card T := by
  sorry

theorem through_origin_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    ((fullRows n).filter (fun p => p ∅ = 0)).card ≤ Fintype.card T := by
  sorry

theorem through_profile_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n)
    (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    ((fullRows n).filter (fun p => p ∅ = 0)).card ≤ Fintype.card T := by
  sorry

theorem positive_site_iff {n : ℕ}
    (hn : 3 ≤ n) (t : Table n)
    (ht : ∀ z, 0 < t z) (h : normalized (fourier t)) :
    closedCFN t ↔ ∀ r ∈ positiveRows n, 0 ≤ pair (siteNormal r) t := by
  sorry

theorem normalized_site_minimum {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) :
    (∃ c : T → Table n, ∃ b : T → ℝ,
      ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
        (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) ↔
      (fullRows n).card ≤ Fintype.card T + (2^(n-1) - 1) := by
  sorry

theorem tight_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2^(n-1) + 1 ≤ (tightTests c b).card := by
  sorry

theorem all_site_count {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    (fullRows n).card + 2 ≤ Fintype.card T := by
  sorry

theorem all_site_minimum {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) :
    (∃ c : T → Table n, ∃ b : T → ℝ,
      ∀ t : Table n, (∀ z, 0 < t z) → (∑ z, t z) = 1 →
        (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) ↔
      (fullRows n).card + 2 ≤ Fintype.card T := by
  sorry

theorem common_profiles {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ u : ↥(fullRows n) → Profile n,
      (∀ p, normalized (endpointSum (u p)) ∧ ¬ InStar n (endpointSum (u p))) ∧
      (∀ p q, p ≠ q → InStar n (meanProfile (endpointSum (u p)) (endpointSum (u q)))) ∧
      ∀ p : ↥(fullRows n), p.val ∈ positiveRows n →
        ∀ z, 0 < ∑ S, u p S * starTable (endpoint S) z := by
  sorry

theorem midpoint_profiles {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (P : T → Profile n → Prop)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, P j q))
    (hconv : ∀ j q r, ¬ P j q → ¬ P j r → ¬ P j (meanProfile q r)) :
    (fullRows n).card ≤ Fintype.card T := by
  sorry

theorem midpoint_positive {n : ℕ}
    {T : Type} [Fintype T] (hn : 3 ≤ n) (P : T → Table n → Prop)
    (hdesc : ∀ t, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, P j t))
    (hconv : ∀ j t v, ¬ P j t → ¬ P j v → ¬ P j (fun z => (t z + v z)/2)) :
    (positiveRows n).card ≤ Fintype.card T := by
  sorry

theorem force_step {n : ℕ}
    {q : Profile n} (h0 : ∀ X, 0 ≤ q X) (hq : parityRows q)
    {B Y : Subsets n} (ho : ¬ Even B.card)
    (hs : ∀ X ⊆ B, 0 < q X →
      X.card + 3 = B.card ∨ X.card + 2 = B.card ∨ X = Y)
    (hh : ∃ X ⊆ B, 0 < q X ∧ X.card + 3 = B.card) : 0 < q Y := by
  sorry

theorem terminal_layer {n : ℕ} {R U : Subsets n} {k : ℕ}
    (hu : Disjoint R U) (he : Even (R.card+k))
    (a : Subsets n → Fin n) (ha : ∀ T, a T ∈ R) :
    tipLayer R U (k+3) a (lastRow R U (k+3) a) := by
  sorry

theorem attach_layer {n : ℕ} {R U : Subsets n} {k : ℕ}
    {a : Subsets n → Fin n} {p : Profile n}
    (hu : Disjoint R U) (he : Even (R.card+k)) (ht : tipLayer R U (k+3) a p) :
    baseLayer R U k (attach R U k p) := by
  sorry

theorem lift_layer {n : ℕ} {R U : Subsets n} {k : ℕ} {p q : Profile n} {a : Subsets n → Fin n}
    (hu : Disjoint R U) (he : Even (R.card+k))
    (ha : ∀ T, a T ∈ R) (h : tipLayer R U (k+3) a p)
    (h0 : ∀ X, 0 ≤ q X) (hq : parityRows q)
    (hs : supportedOn (R ∪ U) q (attach R U k p)) (hh : hitsLayer R U k q) :
    ∀ T ∈ U.powersetCard (k+3), 0 < q (R.erase (a T) ∪ T) := by
  sorry

theorem descend_support {n : ℕ} {R U : Subsets n} {k : ℕ} {p q : Profile n}
    {j : Fin n} (hu : Disjoint R U) (hj : j ∈ R)
    (hs : supportedOn (R ∪ U) q (attach R U k p)) :
    supportedOn (R.erase j ∪ U) q p := by
  sorry

theorem row_family {n : ℕ} {R U C : Subsets n} {k : ℕ}
    (l : ℕ) (hu : Disjoint R U) (he : Even (R.card+k))
    (hc : C ⊆ R) (hd : C.card + l ≤ R.card) :
    ∃ p, distinguishes R U C k (k+3*(l+1)) p := by
  sorry

theorem row_at {n : ℕ}
    {p : Profile n} {S : Subsets n}
    (h : balanced ((oddList n).map column) p) (hs : 0 < p S) :
    ∃ q ∈ fullRows n, active q ⊆ active p ∧ 0 < q S := by
  sorry

theorem subset_row_count {n : ℕ}
    (s l : ℕ) (hs : Even s) (hl : l < s) (hn : s ≤ n) :
    (s-l) ^ ((n-s).choose (3*(l+1))) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  sorry

theorem central_bound (d : ℕ) :
    2^(6*d) / (6*d+1) ≤ (6*d).choose (3*d) := by
  sorry

theorem double_exponential_rows {n : ℕ}
    (d : ℕ) (hd : 0 < d) (hn : 7*d+2 ≤ n) :
    2 ^ ((6*d).choose (3*d)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  sorry

theorem double_exponential_profile_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 7*d+2 ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ ((6*d).choose (3*d)) ≤ Fintype.card T := by
  sorry

theorem double_exponential_positive_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 7*d+2 ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ p : Table n, (∀ z, 0 < p z) → (∑ z, p z) = 1 →
      (closedCFN p ↔ ∀ j, b j ≤ pair (c j) p)) :
    2 ^ ((6*d).choose (3*d)) ≤ Fintype.card T := by
  sorry

theorem oscillating_scalar : ∃ p, oscillating p := by
  sorry

theorem radial_parity {n : ℕ} {R : Subsets n}
    {s : ℕ → ℝ} (he : Even R.card)
    (hs : ∀ t, ¬ Even t → oddBalance s t) : parityRows (radial R s) := by
  sorry

theorem shell_balance_core {n : ℕ}
    {R T : Subsets n} {q : Profile n} (he : Even R.card)
    (hd : Disjoint R T) (hs : ∀ X ⊆ R ∪ T, ¬ R ⊆ X → q X = 0)
    (hq : parityRows q) (k : ℕ) (hk : k ≤ T.card) (ho : ¬ Even k) :
    oddBalance (shellMean T (fun X => q (R ∪ X))) k := by
  sorry

theorem forced_shells {s w : ℕ → ℝ} (hs : oscillating s) {K : ℕ} (hk : ¬ Even K)
    (hw : ∀ k ≤ K, ¬ Even k → oddBalance w k)
    (hz : ∀ j ≤ K, s j = 0 → w j = 0) :
    ∀ i ≤ K, w i = w 0 * s i := by
  sorry

theorem marked_layer {n : ℕ} {R : Subsets n} {s : ℕ → ℝ} {a : Subsets n → Fin n}
    (hr : Even R.card) (hs : oscillating s)
    (j : ℕ) (ha : ∀ T, a T ∈ R) : baseLayer R Rᶜ 0 (marked R s (4*j+2) a) := by
  sorry

theorem marked_family {n : ℕ} {R : Subsets n} {s : ℕ → ℝ}
    (hr : Even R.card) (hs : oscillating s)
    (j : ℕ) : distinguishes R Rᶜ R 0 (4*j+3) (marked R s (4*j+2)) := by
  sorry

theorem marked_row_count {n : ℕ}
    (s j : ℕ) (hs : Even s) (hp : 0 < s) (hn : s ≤ n) :
    s ^ ((n-s).choose (4*j+3)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  sorry

theorem central_marked {n : ℕ}
    (d : ℕ) (hd : 0 < d) (hn : 8*d ≤ n) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ ((fullRows n).filter (fun q => q ∅ = 0)).card := by
  sorry

theorem central_marked_estimate (d : ℕ) (hd : 0 < d) :
    2^(8*d-2) ≤ (8*d-1) * (8*d-2).choose (4*d-1) := by
  sorry

theorem central_profile_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 8*d ≤ n) (c : T → Profile n) (b : T → ℝ)
    (hdesc : ∀ q, normalized q → (InStar n q ↔ ∀ j, b j ≤ pair (c j) q)) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ Fintype.card T := by
  sorry

theorem central_symmetric_count {n : ℕ}
    {T : Type} [Fintype T] (d : ℕ) (hd : 0 < d)
    (hn : 8*d ≤ n) (c : T → Table n) (b : T → ℝ)
    (hdesc : ∀ t : Table n, (∀ z, 0 < t z) → normalized (fourier t) →
      (closedCFN t ↔ ∀ j, b j ≤ pair (c j) t)) :
    2 ^ ((8*d-2).choose (4*d-1)) ≤ Fintype.card T := by
  sorry

theorem projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    InProjection n X Y ↔ Halfspaces n X Y := by
  sorry

theorem halfspaces_certificate {n : ℕ} (hn : 4 ≤ n) {X Y : ℝ}
    (h : Halfspaces n X Y) : Nonempty (FanCertificate n X Y) := by
  sorry

theorem certificate_projection {n : ℕ} {X Y : ℝ}
    (c : FanCertificate n X Y) : InProjection n X Y := by
  sorry

theorem full_projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    (∃ q : Finset (Fin n) → ℝ, InStar n q ∧
      X = 2 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, q A ∧
      Y = 24 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, q A) ↔
      Halfspaces n X Y := by
  sorry

theorem normalized_four (x y : ℝ) :
    NormalizedProjection 4 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧ 2 * x - 1 ≤ y := by
  sorry

theorem normalized_five (x y : ℝ) :
    NormalizedProjection 5 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧
      (2 / 3 : ℝ) * x - 1 / 5 ≤ y ∧ 2 * x - 1 ≤ y := by
  sorry

theorem robust_nonmembership {n : ℕ} (hn : 4 ≤ n)
    (X Y X' Y' eX eY : ℝ)
    (hX : |X' - X| ≤ eX) (hY : |Y' - Y| ≤ eY)
    (hgap : 4 * eX + eY < 4 * X - Y - 24) :
    ¬ InProjection n X' Y' := by
  sorry

theorem flat_star_of_threshold {n : ℕ} (hn : 3 ≤ n) (x : ℝ)
    (hx : 0 ≤ x) (hbound : pairCount n * x ≤ 6) : InStar n (flatProfile x) := by
  sorry

theorem full_flat_iff {n : ℕ} (hn : 4 ≤ n) (x : ℝ) :
    InStar n (flatProfile x) ↔ 0 ≤ x ∧ pairCount n * x ≤ 6 := by
  sorry

theorem degree_two_fourier (n : ℕ) (x : ℝ) (A : Finset (Fin n)) :
    fourier (degreeTwoDensity n x) A = flatProfile x A := by
  sorry

theorem degree_two_density_formula (n : ℕ) (x : ℝ) (z : Fin n → Bool) :
    degreeTwoDensity n x z =
      densityNumerator n x (∑ i : Fin n, realSign (z i)) / (2 : ℝ)^n := by
  sorry

theorem five_mass_probability :
    (∀ z : Fin 5 → Bool, 0 < fiveMass z) ∧
      (∑ z : Fin 5 → Bool, fiveMass z) = 1 := by
  sorry

theorem five_moments_exact :
    ∀ A : Finset (Fin 5), fiveMoment A =
      if A = ∅ then 1 else if A.card = 2 then 2 / 5 else 0 := by
  sorry

theorem quintet_mass (z : Site 5) :
    degreeTwoDensity 5 (2/5) z = (fiveMass z : ℝ) := by
  sorry

theorem quintet_four_marginal_star : InStar 4 (flatProfile (2 / 5 : ℝ)) := by
  sorry

theorem quintet_full_not_star : ¬ InStar 5 (flatProfile (2 / 5 : ℝ)) := by
  sorry

theorem every_proper_marginal_obstruction {n : ℕ} (hn : 6 ≤ n) :
    (∀ z : Fin n → Bool, 0 < degreeTwoDensity n (hiddenParameter n) z) ∧
    (∑ z : Fin n → Bool, degreeTwoDensity n (hiddenParameter n) z) = 1 ∧
    (∀ k : ℕ, k < n → ∀ f : Fin k ↪ Fin n,
      InStar k (fourier (marginal f (degreeTwoDensity n (hiddenParameter n))))) ∧
    ¬ InStar n (fourier (degreeTwoDensity n (hiddenParameter n))) := by
  sorry

theorem closed_obstruction {n : ℕ} (hn : 5 ≤ n) :
    (∀ z, 0 < obstruction n z) ∧ (∑ z, obstruction n z) = 1 ∧
    (∀ k : ℕ, k < n → ∀ f : Fin k ↪ Fin n, closedCFN (marginal f (obstruction n))) ∧
    ¬ closedCFN (obstruction n) := by
  sorry

end StarMomentsChallenge
