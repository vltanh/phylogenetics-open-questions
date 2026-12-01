import UncertaintyPooling.LawBridge

namespace UncertaintyPooling

noncomputable section

theorem realize_two_supported {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) (hs : TwoSupported m) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second ∧ ThreeAtomic p := by
  rcases realize_moments_with_support anchor m with ⟨p, hp, hq, hzero⟩
  refine ⟨p, hp, hq, ?_⟩
  rcases hs with ⟨a, b, x, y, hm⟩
  refine ⟨a, b, ?_⟩
  intro k hka hkb
  apply hzero
  rw [hm]
  simp [twoFirst, hka, hkb]

/-- The sparsity predicate certifies an actual support-size bound, not just a
choice of index set containing many zero-weight placeholders. -/
theorem three_atomic_card {R : Type*} [Fintype R] [DecidableEq R]
    (p : AtomicLaw (Option R) R) (hs : ThreeAtomic p) :
    (Finset.univ.filter (fun a => p.weight a ≠ 0)).card ≤ 3 := by
  classical
  rcases hs with ⟨a, b, h⟩
  have hsub : Finset.univ.filter (fun o => p.weight o ≠ 0) ⊆
      ({none, some a, some b} : Finset (Option R)) := by
    intro o ho
    cases o with
    | none => simp
    | some k =>
      by_cases hka : k = a
      · simp [hka]
      · by_cases hkb : k = b
        · simp [hkb]
        · exact False.elim ((Finset.mem_filter.mp ho).2 (h k hka hkb))
  have hcard : ({none, some a, some b} : Finset (Option R)).card ≤ 3 := by
    by_cases hab : a = b
    · subst b
      simp
    · simp [hab]
  exact le_trans (Finset.card_le_card hsub) hcard

/-- Every point of the sharp interval admits at most three nonzero-weight
atoms per study, independently of the number of pages. -/
theorem sharp_three_atom_identification {I R : Type*}
    [Fintype I] [Fintype R] [DecidableEq R]
    (many : 3 ≤ Fintype.card R) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hnorm : ∑ i, w i = 1) (s : I → Study R) (j : R)
    (win : 0 < upperPool w s j) (t : ℝ) :
    (∃ p : I → AtomicLaw (Option R) R,
      (∀ i, AtomicSummary (s i) (p i)) ∧ AtomicPoolMean w p j t ∧
      ∀ i, ThreeAtomic (p i)) ↔
      max 0 (lowerPool w s j) ≤ t ∧ t ≤ upperPool w s j := by
  classical
  constructor
  · rintro ⟨p, hp, ht, _⟩
    exact (sharp_atomic_identification many hw hnorm s j win t).mp ⟨p, hp, ht⟩
  · rintro ⟨hl, hu⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) hl
    have hL : lowerPool w s j ≤ t := le_trans (le_max_right _ _) hl
    rcases attain_pooled_score_sparse many hw s j t hL hu with ⟨m, hm, hf, hs⟩
    have hmean : MeanScore (poolScore w m) j t := by
      refine ⟨ht0, ?_, ?_⟩
      · intro hz k
        by_cases hkj : k = j
        · subst k
          linarith
        · have hk := (pooled_score_bounds hw hm k).2
          have hpair := upper_pool_valid hw s j k (Ne.symm hkj)
          linarith
      · intro hp
        exact hf
    choose p hp1 hp2 hps using fun i => realize_two_supported (s i).ray (m i) (hs i)
    have heq1 : ∀ i, (m i).first = atomicFirst (p i) := fun i => (hp1 i).symm
    have heq2 : ∀ i, (m i).second = atomicSecond (p i) := fun i => (hp2 i).symm
    refine ⟨p, ?_, ?_, hps⟩
    · intro i
      exact (atomic_summary_iff_compatible (s i) (p i) (m i) (heq1 i) (heq2 i)).mpr (hm i)
    · exact (atomic_pool_mean_iff_score hw hnorm p m heq1 heq2 j t).mpr hmean

end

end UncertaintyPooling
