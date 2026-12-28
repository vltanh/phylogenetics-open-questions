import FixedRadiusHardness.NNI

namespace FixedRadiusHardness

variable {A : Type*} {p : ℕ}

theorem uncorrected_amplified_total (addr : A → Path) (F : Fin p → Tree A) (k s : ℕ) :
    unrootedTotal addr (amplified F k s) =
      (repetitions p k s : ℝ)*rootedTotal addr F + offset p k s := by
  unfold unrootedTotal amplified
  simp_rw [copy_root_identity 1 1 addr (by norm_num) (by norm_num)]
  simp [repetitions,offset,rootedTotal,Finset.sum_add_distrib,← Finset.mul_sum,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
  ring

theorem amplified_tip_count (F : Fin p → Tree A) (k s : ℕ) :
    (∑ i, tips (amplified F k s i)) = repetitions p k s*(∑ i, tips (F i)) := by
  simp [amplified,copies_tips,repetitions,Finset.mul_sum,Nat.add_assoc]

theorem amplified_labels [DecidableEq A] (F : Fin p → Tree A) (k s : ℕ) (i : Fin p) :
    labels (amplified F k s i) = labels (F i) :=
  copies_labels (F i) _

theorem unchanged_corrects (F : Fin p → Tree A) (k : ℕ) : Corrects k F F := by
  intro i
  exact ⟨0,Nat.zero_le k,Walk.zero (F i)⟩

theorem total_correction_bound [DecidableEq A] [Fintype A] (S : Species A)
    (F U : Fin p → Tree A) (k : ℕ) (hc : Corrects k F U) :
    unrootedTotal (address S.tree) F-errorBudget p k (Fintype.card A) ≤
      unrootedTotal (address S.tree) U ∧
    unrootedTotal (address S.tree) U ≤
      unrootedTotal (address S.tree) F+errorBudget p k (Fintype.card A) := by
  have hi (i : Fin p) := abs_le.mp (species_within_bound S (hc i))
  have hl : (∑ i, (bestRoot 1 1 (address S.tree) (F i) -
      (k : ℝ)*nniBound (Fintype.card A))) ≤
      ∑ i, bestRoot 1 1 (address S.tree) (U i) := by
    apply Finset.sum_le_sum
    intro i _
    have h := (hi i).1
    rw [species_tips S] at h
    linarith
  have hu : (∑ i, bestRoot 1 1 (address S.tree) (U i)) ≤
      ∑ i, (bestRoot 1 1 (address S.tree) (F i) +
        (k : ℝ)*nniBound (Fintype.card A)) := by
    apply Finset.sum_le_sum
    intro i _
    have h := (hi i).2
    rw [species_tips S] at h
    linarith
  have hs : (∑ _i : Fin p, (k : ℝ)*nniBound (Fintype.card A)) =
      errorBudget p k (Fintype.card A) := by
    simp [errorBudget,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  have hpair := And.intro hl hu
  simpa only [unrootedTotal,Finset.sum_sub_distrib,Finset.sum_add_distrib,hs] using hpair

/-- Every corrected candidate lies above this lower bound; the uncorrected
amplified forest realizes the displayed upper endpoint exactly. -/
theorem amplified_candidate_lower [DecidableEq A] [Fintype A] (S : Species A)
    (F U : Fin p → Tree A) (k : ℕ)
    (hc : Corrects k (amplified F k (Fintype.card A)) U) :
    (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A)-errorBudget p k (Fintype.card A) ≤
      unrootedTotal (address S.tree) U := by
  have h := (total_correction_bound S _ U k hc).1
  rwa [uncorrected_amplified_total] at h

/-- The interval applies to an actual minimum correction. Its lower bound
comes from every candidate, and its upper bound from the unchanged witness. -/
theorem minimum_correction_interval [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (q : ℝ)
    (hq : IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} q) :
    (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A)-errorBudget p k (Fintype.card A) ≤ q ∧
    q ≤ (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A) := by
  obtain ⟨U,hU,rfl⟩ := hq.1
  constructor
  · exact amplified_candidate_lower S F U k hU
  · have hw := unchanged_corrects (amplified F k (Fintype.card A)) k
    have hm := hq.2 ⟨amplified F k (Fintype.card A),hw,rfl⟩
    simpa only [uncorrected_amplified_total] using hm

theorem allowed_minimum_interval [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (Allowed : (Fin p → Tree A) → Prop)
    (hself : Allowed (amplified F k (Fintype.card A)))
    (hsub : ∀ U, Allowed U → Corrects k (amplified F k (Fintype.card A)) U)
    (q : ℝ) (hq : IsLeast {x | ∃ U, Allowed U ∧ unrootedTotal (address S.tree) U = x} q) :
    (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A)-errorBudget p k (Fintype.card A) ≤ q ∧
    q ≤ (repetitions p k (Fintype.card A) : ℝ)*rootedTotal (address S.tree) F +
        offset p k (Fintype.card A) := by
  obtain ⟨U,hU,rfl⟩ := hq.1
  constructor
  · exact amplified_candidate_lower S F U k (hsub U hU)
  · have hm := hq.2 ⟨amplified F k (Fintype.card A),hself,rfl⟩
    simpa only [uncorrected_amplified_total] using hm

theorem exact_integer_decoder [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (q : ℝ)
    (hq : IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} q) :
    Int.ceil ((q-(offset p k (Fintype.card A) : ℝ))/repetitions p k (Fintype.card A)) =
      rootedScore (address S.tree) F := by
  have hb := minimum_correction_interval S F k q hq
  have hR : (0 : ℝ) < repetitions p k (Fintype.card A) := by
    simp only [repetitions,Nat.cast_add,Nat.cast_ofNat]
    positivity
  have he : (repetitions p k (Fintype.card A) : ℝ) =
      (errorBudget p k (Fintype.card A) : ℝ)+2 := by simp [repetitions]
  apply Int.ceil_eq_iff.mpr
  rw [rootedScore_cast]
  constructor
  · apply (lt_div_iff₀ hR).mpr
    nlinarith [hb.1]
  · apply (div_le_iff₀ hR).mpr
    nlinarith [hb.2]

/-- Exact decision reduction at each species tree. No minimum-existence
hypothesis is used: feasibility quantifies actual corrected gene trees. -/
theorem fixed_species_threshold [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (b : ℤ) :
    (∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U ≤
        (repetitions p k (Fintype.card A) : ℝ)*(b : ℝ)+offset p k (Fintype.card A)) ↔
    rootedScore (address S.tree) F ≤ b := by
  constructor
  · rintro ⟨U,hU,hb⟩
    have hlo := amplified_candidate_lower S F U k hU
    by_contra hnot
    have hi : b+1 ≤ rootedScore (address S.tree) F := by omega
    have hi' : (b : ℝ)+1 ≤ rootedTotal (address S.tree) F := by
      rw [← rootedScore_cast]
      exact_mod_cast hi
    have hR : (0 : ℝ) ≤ repetitions p k (Fintype.card A) := Nat.cast_nonneg _
    have hm := mul_le_mul_of_nonneg_left hi' hR
    have he : (repetitions p k (Fintype.card A) : ℝ) =
        (errorBudget p k (Fintype.card A) : ℝ)+2 := by simp [repetitions]
    nlinarith
  · intro hb
    refine ⟨amplified F k (Fintype.card A),unchanged_corrects _ k,?_⟩
    rw [uncorrected_amplified_total]
    have hb' : rootedTotal (address S.tree) F ≤ (b : ℝ) := by
      rw [← rootedScore_cast]
      exact_mod_cast hb
    have hm := mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (repetitions p k (Fintype.card A)) : (0 : ℝ) ≤ _)
    linarith

theorem minimum_threshold [DecidableEq A] [Fintype A] (S : Species A)
    (F : Fin p → Tree A) (k : ℕ) (b : ℤ) (q : ℝ)
    (hq : IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} q) :
    q ≤ (repetitions p k (Fintype.card A) : ℝ)*(b : ℝ)+offset p k (Fintype.card A) ↔
      rootedScore (address S.tree) F ≤ b := by
  constructor
  · intro hb
    obtain ⟨U,hU,he⟩ := hq.1
    apply (fixed_species_threshold S F k b).mp
    exact ⟨U,hU,by simpa only [he] using hb⟩
  · intro hb
    obtain ⟨U,hU,he⟩ := (fixed_species_threshold S F k b).mpr hb
    exact le_trans (hq.2 ⟨U,hU,rfl⟩) he

theorem species_threshold_reduction [DecidableEq A] [Fintype A]
    (F : Fin p → Tree A) (k : ℕ) (b : ℤ) :
    (∃ S : Species A, rootedScore (address S.tree) F ≤ b) ↔
    ∃ (S : Species A) (U : Fin p → Tree A),
      Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U ≤
        (repetitions p k (Fintype.card A) : ℝ)*(b : ℝ)+offset p k (Fintype.card A) := by
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨U,hU,hb⟩ := (fixed_species_threshold S F k b).mpr hS
    exact ⟨S,U,hU,hb⟩
  · rintro ⟨S,U,hU,hb⟩
    exact ⟨S,(fixed_species_threshold S F k b).mp ⟨U,hU,hb⟩⟩

/-- Any species tree appearing in a globally optimal corrected solution is
already optimal for the original rooted forest. No tie-breaking is needed. -/
theorem optimal_species_preserved [DecidableEq A] [Fintype A]
    (F U : Fin p → Tree A) (k : ℕ) (S : Species A)
    (hU : Corrects k (amplified F k (Fintype.card A)) U)
    (hopt : ∀ (S' : Species A) (U' : Fin p → Tree A),
      Corrects k (amplified F k (Fintype.card A)) U' →
      unrootedTotal (address S.tree) U ≤ unrootedTotal (address S'.tree) U') :
    ∀ S' : Species A, rootedScore (address S.tree) F ≤ rootedScore (address S'.tree) F := by
  intro S'
  apply (fixed_species_threshold S F k (rootedScore (address S'.tree) F)).mp
  refine ⟨U,hU,?_⟩
  have h := hopt S' (amplified F k (Fintype.card A)) (unchanged_corrects _ k)
  simpa only [uncorrected_amplified_total,rootedScore_cast] using h

theorem minimum_optimizer_preserved [DecidableEq A] [Fintype A]
    (F : Fin p → Tree A) (k : ℕ) (q : Species A → ℝ)
    (hq : ∀ S, IsLeast {x | ∃ U, Corrects k (amplified F k (Fintype.card A)) U ∧
      unrootedTotal (address S.tree) U = x} (q S))
    (S : Species A) (hopt : ∀ S', q S ≤ q S') :
    ∀ S' : Species A, rootedScore (address S.tree) F ≤ rootedScore (address S'.tree) F := by
  intro S'
  apply (minimum_threshold S F k (rootedScore (address S'.tree) F) (q S) (hq S)).mp
  have hu := (minimum_correction_interval S' F k (q S') (hq S')).2
  have hb := le_trans (hopt S') hu
  simpa only [rootedScore_cast] using hb

end FixedRadiusHardness
