module

public import AlloppPrior.AgeDefs

@[expose] public section
namespace AlloppPriorChallenge
open AlloppPrior
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

theorem potential_decreases {d t : ℕ} {e : Event} (hd : 1 ≤ d) (he : legal d t e) :
    nextD d e + 3 * nextT t e < d + 3 * t := by
  sorry

theorem history_counts {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    diploidCount es + 1 = d + 2 * hybridCount es ∧
    tetraploidCount es + hybridCount es = t ∧
    es.length = diploidCount es + tetraploidCount es + hybridCount es := by
  sorry

theorem history_dimension {d t : ℕ} {es : List Event} (h : ValidHistory d t es) :
    es.length + 1 = d + t + 2 * hybridCount es ∧ es.length + 1 ≤ d + 3 * t := by
  sorry

theorem histories_nodup (fuel d t : ℕ) : (histories fuel d t).Nodup := by
  sorry

theorem enumerated_valid (fuel d t : ℕ) (hd : 1 ≤ d) (es : List Event)
    (he : es ∈ histories fuel d t) : ValidHistory d t es := by
  sorry

theorem valid_enumerated {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    (fuel : ℕ) (hlen : es.length ≤ fuel) : es ∈ histories fuel d t := by
  sorry

theorem complete_counts {d t : ℕ} {es : List Event} (h : Complete d t es) :
    diploidCount es + 1 = d + 2 * hybridCount es ∧
    tetraploidCount es + hybridCount es = t ∧
    es.length = diploidCount es + tetraploidCount es + hybridCount es := by
  sorry

theorem complete_dimension {d t : ℕ} {es : List Event} (h : Complete d t es) :
    es.length + 1 = d + t + 2 * hybridCount es ∧ es.length + 1 ≤ d + 3 * t := by
  sorry

theorem enumerated_complete (fuel d t : ℕ) (es : List Event)
    (he : es ∈ histories fuel d t) : Complete d t es := by
  sorry

theorem complete_enumerated {d t : ℕ} {es : List Event} (he : Complete d t es)
    (fuel : ℕ) (hlen : es.length ≤ fuel) : es ∈ histories fuel d t := by
  sorry

theorem complete_support (fuel d t : ℕ) (hf : d + 3 * t ≤ fuel + 1) (es : List Event) :
    es ∈ histories fuel d t ↔ Complete d t es := by
  sorry

theorem complete_exists (fuel d t : ℕ) (hd : 0 < d + t) (hf : d + 3*t ≤ fuel+1) :
    ∃ es, Complete d t es := by
  sorry

theorem complete_count_exists (d t h : ℕ) (hd : 0 < d + t)
    (ht : (t = 0 ∧ h = 0) ∨ (1 ≤ h ∧ h ≤ t)) :
    ∃ es, Complete d t es ∧ hybridCount es = h := by
  sorry

theorem complete_count_iff (d t h : ℕ) (hd : 0 < d + t) :
    (∃ es, Complete d t es ∧ hybridCount es = h) ↔
      (t = 0 ∧ h = 0) ∨ (1 ≤ h ∧ h ≤ t) := by
  sorry

theorem totalRate_pos {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    0 < totalRate a theta d t := by
  sorry

theorem outgoing_mass {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} (hd : 1 ≤ d) (hstop : ¬ (d = 1 ∧ t = 0)) :
    (∑ _i ∈ Finset.range (d.choose 2), a / totalRate a theta d t) +
    (∑ _i ∈ Finset.range (t.choose 2), 2 / totalRate a theta d t) +
    (∑ _i ∈ Finset.range t, theta / totalRate a theta d t) = 1 := by
  sorry

theorem clock_normalized (qs : List ℝ) (hqs : ∀ q ∈ qs, 0 < q) : clockIntegral qs = 1 := by
  sorry

theorem event_density_integral {q c : ℝ} (hq : 0 < q) :
    (∫⁻ x : ℝ, eventDensity q c x) = ENNReal.ofReal (c / q) := by
  sorry

theorem event_density_formula {q c x : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    eventDensity q c x = ENNReal.ofReal (c * Real.exp (-(q * x))) := by
  sorry

theorem path_density_positive {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (d t : ℕ) (es : List Event) (xs : List ℝ) (hlen : es.length = xs.length) :
    0 < pathDensity scale a theta d t es xs := by
  sorry

theorem all_histories_pgf {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (z : ℝ) (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta z fuel d t = countPGF theta z t := by
  sorry

theorem history_normalized {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepPGF a theta 1 fuel d t = 1 := by
  sorry

theorem history_sum_eq_stepPGF (a theta z : ℝ) (fuel d t : ℕ) :
    ((histories fuel d t).map (pathFactor a theta z d t)).sum = stepPGF a theta z fuel d t := by
  sorry

theorem history_clocks_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {scale a theta : ℝ} (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta) :
    ∀ q ∈ pathClocks scale a theta d t es, 0 < q := by
  sorry

theorem history_weight_positive {d t : ℕ} {es : List Event} (he : ValidHistory d t es)
    {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta) :
    0 < pathFactor a theta 1 d t es := by
  sorry

theorem continuous_history_normalized {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathFactor a theta 1 d t es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum = 1 := by
  sorry

theorem path_integral {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    {d t : ℕ} {es : List Event} (he : ValidHistory d t es) {c : ℝ} (hc : 0 ≤ c) :
    gapMass es.length (fun xs => c * pathDensity scale a theta d t es xs) =
      ENNReal.ofReal (c * pathFactor a theta 1 d t es) := by
  sorry

theorem prior_integral {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es =>
      (gapMass es.length (pathDensity scale a theta d t es)).toReal).sum = 1 := by
  sorry

theorem hybrid_pgf_product (theta z : ℝ) (t : ℕ) :
    countPGF theta z t = ∏ i ∈ Finset.range t, ((i : ℝ) + theta * z) / ((i : ℝ) + theta) := by
  sorry

theorem rising_pos {theta : ℝ} (htheta : 0 < theta) (n : ℕ) : 0 < rising theta n := by
  sorry

theorem countMass_stirling {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    countMass theta n h = (Nat.stirlingFirst n h : ℝ) * theta ^ h / rising theta n := by
  sorry

theorem all_histories_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h = countMass theta t h := by
  sorry

theorem countMass_nonneg {theta : ℝ} (htheta : 0 < theta) (n h : ℕ) :
    0 ≤ countMass theta n h := by
  sorry

theorem countMass_pos {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : 1 ≤ h) (hhn : h ≤ n) : 0 < countMass theta n h := by
  sorry

theorem countMass_eq_zero_of_gt {theta : ℝ} (htheta : 0 < theta) (n h : ℕ)
    (hh : n < h) : countMass theta n h = 0 := by
  sorry

theorem countMass_empty (theta : ℝ) : countMass theta 0 0 = 1 := by
  sorry

theorem exact_hybrid_count {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    stepMass a theta fuel d t h =
      (Nat.stirlingFirst t h : ℝ) * theta ^ h / rising theta t := by
  sorry

theorem history_sum_eq_stepMass (a theta : ℝ) (fuel d t h : ℕ) :
    ((histories fuel d t).map (pathCountWeight a theta d t h)).sum =
      stepMass a theta fuel d t h := by
  sorry

theorem continuous_count_mass {scale a theta : ℝ}
    (hs : 0 < scale) (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1) :
    ((histories fuel d t).map fun es => pathCountWeight a theta d t h es *
      (clockIntegral (pathClocks scale a theta d t es)).toReal).sum =
      countMass theta t h := by
  sorry

theorem orientPair_injective {A : Type*} (p : A × A) (hp : p.1 ≠ p.2) :
    Function.Injective (orientPair p) := by
  sorry

theorem markingVector_injective {I : Type*} (p : I → ℕ × ℕ) :
    Function.Injective (markingVector p) := by
  sorry

theorem markingVector_complete {I : Type*} (p v : I → ℕ × ℕ)
    (hv : ∀ i, v i = p i ∨ v i = ((p i).2, (p i).1)) :
    ∃ b : OrientationIndex p → Bool, markingVector p b = v := by
  sorry

theorem distinct_markings {I : Type*} [Fintype I] (p : I → ℕ × ℕ) :
    (Finset.univ.image (markingVector p)).card = 2 ^ Fintype.card (OrientationIndex p) := by
  sorry

theorem quotient_density {I : Type*} [Fintype I] (p : I → ℕ × ℕ) (density : ℝ) :
    (∑ _b : OrientationIndex p → Bool, density) =
      (2 : ℝ) ^ Fintype.card (OrientationIndex p) * density := by
  sorry

theorem orientPair_temporal {A : Type*} [LinearOrder A] (p : A × A) (b : Bool) (h : A) :
    (h < (orientPair p b).1 ∧ h < (orientPair p b).2) ↔ (h < p.1 ∧ h < p.2) := by
  sorry

theorem orientPair_incidence {A : Type*} [DecidableEq A] (p : A × A) (b : Bool) (x : A) :
    (if (orientPair p b).1 = x then 1 else 0 : ℕ) +
      (if (orientPair p b).2 = x then 1 else 0 : ℕ) =
    (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0) := by
  sorry

theorem fibre_mass_preserved {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) : (∑ b, fibreMass w key b) = ∑ a, w a := by
  sorry

theorem marked_lift_split {I : Type*} [Fintype I] (p : I → ℕ × ℕ) (weight : ℝ) :
    (∑ _b : OrientationIndex p → Bool,
      weight / (2 : ℝ) ^ Fintype.card (OrientationIndex p)) = weight := by
  sorry

theorem retarget_history_class {a theta : ℝ} (ha : 0 < a) (htheta : 0 < theta)
    (fuel d t h : ℕ) (hd : 1 ≤ d) (hf : d + 3 * t ≤ fuel + 1)
    (target : ℝ) (hp : countMass theta t h ≠ 0) :
    ((histories fuel d t).map fun es =>
      (target / countMass theta t h) * pathCountWeight a theta d t h es).sum = target := by
  sorry

theorem retarget_fibre {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (b : B)
    (hold : fibreMass w key b = old b) (hb : old b ≠ 0) :
    fibreMass (retarget w key old target) key b = target b := by
  sorry

theorem retarget_normalized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (old target : B → ℝ)
    (hold : ∀ b, fibreMass w key b = old b) (hpos : ∀ b, old b ≠ 0)
    (htarget : ∑ b, target b = 1) : (∑ x, retarget w key old target x) = 1 := by
  sorry

theorem retarget_conditionals {A B : Type*}
    (w : A → ℝ) (key : A → B) (old target : B → ℝ) (x : A)
    (hold : old (key x) ≠ 0) (htarget : target (key x) ≠ 0) :
    retarget w key old target x / target (key x) = w x / old (key x) := by
  sorry

theorem absolute_age_integral {r : ℝ} (hr : 0 < r) (m : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    gapMass m (fun xs => c * ageProduct r b xs) =
      ENNReal.ofReal (c * Real.exp (-(r*m*b)) / m.factorial) := by
  sorry

theorem age_normalized {r : ℝ} (hr : 0 < r) (w : List Event → ℝ)
    (hs : List (List Event)) (hw : ∀ es ∈ hs, 0 ≤ w es)
    (hz : 0 < ageNormalizer w hs) :
    (hs.map fun es => (gapMass es.length (agePrior r w hs es)).toReal).sum = 1 := by
  sorry

theorem age_prior_positive {r : ℝ} (hr : 0 < r) (w : List Event → ℝ)
    (hs : List (List Event)) (hz : 0 < ageNormalizer w hs)
    (es : List Event) (hw : 0 < w es) (xs : List ℝ) :
    0 < agePrior r w hs es xs := by
  sorry

theorem count_score_ratio (r : ℝ) (w : List Event → ℝ)
    (hs : List (List Event)) (hz : ageNormalizer w hs ≠ 0)
    (es fs : List Event) (xs ys : List ℝ) :
    agePrior r w hs es xs / agePrior r w hs fs ys =
    (w es * ageProduct r 0 xs) / (w fs * ageProduct r 0 ys) := by
  sorry

theorem ageDP_sum (g : ℕ → ℝ) (fuel d t h : ℕ) :
    ((histories fuel d t).map fun es => g (h + hybridCount es)).sum = ageDP g fuel d t h := by
  sorry

theorem ageDP_normalizer (v : ℕ → ℝ) (fuel d t : ℕ) :
    ageNormalizer (fun es => v (hybridCount es)) (histories fuel d t) =
      ageDP (dimensionWeight d t v) fuel d t 0 := by
  sorry

theorem age_positive (w : List Event → ℝ) (fuel d t : ℕ)
    (hd : 0 < d + t) (hf : d + 3*t ≤ fuel+1)
    (hw : ∀ es, Complete d t es → 0 < w es) :
    0 < ageNormalizer w (histories fuel d t) := by
  sorry

theorem count_score_mass {r : ℝ} (hr : 0 < r)
    (v : ℕ → ℝ) (hv : ∀ h, 0 ≤ v h) (fuel d t : ℕ) :
    ((histories fuel d t).map fun es =>
      (gapMass es.length fun xs => v (hybridCount es) * ageProduct r 0 xs).toReal).sum =
      ageDP (dimensionWeight d t v) fuel d t 0 := by
  sorry

theorem normalized_network_prior {r : ℝ} (hr : 0 < r)
    (v : ℕ → ℝ) (hv : ∀ h, 0 < v h) (fuel d t : ℕ)
    (hd : 0 < d + t) (hf : d + 3 * t ≤ fuel + 1) :
    0 < ageDP (dimensionWeight d t v) fuel d t 0 ∧
    ((histories fuel d t).map fun es =>
      (gapMass es.length fun xs =>
        v (hybridCount es) / ageDP (dimensionWeight d t v) fuel d t 0 *
          ageProduct r 0 xs).toReal).sum = 1 := by
  sorry

end AlloppPriorChallenge
