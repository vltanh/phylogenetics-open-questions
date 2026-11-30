module

public import BinaryNCM.Main

/-! Exact restatements of the independent Challenge, proved from the library.
Source-reviewed draft: no compilation or comparator result is claimed. -/

@[expose] public section
namespace BinaryNCMChallenge

open scoped BigOperators

open BinaryNCM

/- Theorem 1(a) -/
theorem unique_mp (B : ℕ) (t : Topology) : IsMP B t ↔ t = 0 := by
  exact BinaryNCM.unique_mp B t

/- Theorem 1(a), first score -/
theorem base_score (B : ℕ) : dataScore B 0 = 5 * B + 2 := by
  exact BinaryNCM.base_score B

/- Theorem 1(a), second score -/
theorem alternative_score (B : ℕ) : dataScore B 1 = 5 * B + 3 := by
  exact BinaryNCM.alternative_score B

/- Lemma 4, continuous box maximum -/
theorem continuous_maximum {u : ℝ} (hu : 0 ≤ u) (t : Topology) (f : Character) :
    (∀ p, InBox u p → probability t f p ≤ siteML u t f) ∧
      ∃ p, InBox u p ∧ probability t f p = siteML u t f := by
  exact BinaryNCM.continuous_maximum hu t f

/- Lemma 4, independent sites -/
theorem independent_sites_maximum {ι : Type*} [Fintype ι]
    {u : ℝ} (hu : 0 ≤ u) (h1 : u ≤ 1) (t : Topology) (f : ι → Character) :
    (∀ p : ι → Params, (∀ i, InBox u (p i)) →
      (∏ i, probability t (f i) (p i)) ≤ ∏ i, siteML u t (f i)) ∧
    ∃ p : ι → Params, (∀ i, InBox u (p i)) ∧
      (∏ i, probability t (f i) (p i)) = ∏ i, siteML u t (f i) := by
  exact BinaryNCM.independent_sites_maximum hu h1 t f

/- Lemma 5, cherry maximum -/
theorem cherry_maximum {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pairChar 0 1) = cherryValue u := by
  exact BinaryNCM.cherry_maximum hu hh

/- Lemma 5, cross-cherry maximum -/
theorem cross_maximum {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) :
    siteML u 0 (pairChar 0 2) = crossValue u := by
  exact BinaryNCM.cross_maximum hu hh

/- Theorem 1(b) -/
theorem base_likelihood {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) (B : ℕ) :
    profile u B 0 = baseLikelihood u B := by
  exact BinaryNCM.base_likelihood hu hh B

/- Theorem 1(c) -/
theorem alternative_likelihood_lower {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2)
    (B : ℕ) : alternativeLower u B ≤ profile u B 1 := by
  exact BinaryNCM.alternative_likelihood_lower hu hh B

/- Theorem 1(d) -/
theorem competitor_beats_mp {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) :
    profile u B 0 < profile u B 1 := by
  exact BinaryNCM.competitor_beats_mp hu hh B hgain

/- Theorem 1(e) -/
theorem strict_global_conflict {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) (t : Topology) :
    IsMP B t → ¬ IsML u B t := by
  exact BinaryNCM.strict_global_conflict hu hh B hgain t

/- Theorem 1(e), nonempty ML set -/
theorem exists_nonparsimony_ml {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (B : ℕ) (hgain : 1 < u * boost u ^ (2 * B + 1)) :
    ∃ t : Topology, IsML u B t ∧ ¬ IsMP B t := by
  exact BinaryNCM.exists_nonparsimony_ml hu hh B hgain

/- Corollary 2(a) -/
theorem amplifier_exists {u : ℝ} (hu : 0 < u) (hr : 1 < boost u) :
    ∃ B : ℕ, 1 < u * boost u ^ (2 * B + 1) := by
  exact BinaryNCM.amplifier_exists hu hr

/- Corollary 2(b) -/
theorem conflict_for_every_low_cap {u : ℝ} (hu : 0 < u) (hh : u ≤ 1 / 2)
    (hr : 1 < boost u) :
    ∃ B : ℕ, (∀ t : Topology, IsMP B t ↔ t = 0) ∧
      (∀ t : Topology, IsMP B t → ¬ IsML u B t) ∧
      ∃ t : Topology, IsML u B t := by
  exact BinaryNCM.conflict_for_every_low_cap hu hh hr

/- Corollary 3(a) -/
theorem eight_site_conflict :
    (∀ t : Topology, IsMP 2 t ↔ t = 0) ∧
    dataScore 2 0 = 12 ∧ dataScore 2 1 = 13 ∧
    (∀ t : Topology, IsMP 2 t → ¬ IsML (1 / 8) 2 t) ∧
    ∃ t : Topology, IsML (1 / 8) 2 t := by
  exact BinaryNCM.eight_site_conflict

/- Corollary 3(b) -/
theorem twenty_site_conflict :
    (∀ t : Topology, IsMP 6 t ↔ t = 0) ∧
    dataScore 6 0 = 32 ∧ dataScore 6 1 = 33 ∧
    (∀ t : Topology, IsMP 6 t → ¬ IsML (1 / 4) 6 t) ∧
    ∃ t : Topology, IsML (1 / 4) 6 t := by
  exact BinaryNCM.twenty_site_conflict

end BinaryNCMChallenge
