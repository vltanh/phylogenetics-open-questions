module

public import AstralRatio.Forced

@[expose] public section

namespace AstralRatio

variable {k H M : ℕ}

def profileGain (q : Support k H M) (r : Fin 4) : ℚ :=
  siteProfileCost q r - (supportErrors k H M q : ℚ)

theorem profile_decomposition (t : Support k H M → Fin 4) :
    profileCost t = instanceOpt k H M + ∑ q, profileGain q (t q) := by
  have he : (∑ q : Support k H M, (supportErrors k H M q : ℚ)) = instanceOpt k H M := by
    simpa only [profileCost, site_central_cost] using
      (central_profile_cost (k := k) (H := H) (M := M))
  simp [profileGain, Finset.sum_sub_distrib, he, profileCost]

theorem forced_window_lower (hk : 3 ≤ k) (i : Fin k) (t : Support k H M → Fin 4)
    (hchange : ∀ q ∈ forcedSingles i ∪ forcedDoubles i, t q ≠ truth q) :
    instanceGap k H M ≤
      ∑ q ∈ forcedSingles i ∪ forcedDoubles i, profileGain q (t q) := by
  have he : (forcedSingles (H := H) (M := M) i).card * ((k : ℚ) - 2) ≤
      ∑ q ∈ forcedSingles i, profileGain q (t q) := by
    calc
      _ = ∑ _q ∈ forcedSingles i, ((k : ℚ) - 2) := by simp <;> ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        have hh := (site_other_cost q (t q) (hchange q (Finset.mem_union_left _ hq))).1
        have her := forcedSingles_errors i q hq
        unfold profileGain
        rw [her]
        norm_num
        linarith
  have hf : (forcedDoubles (H := H) (M := M) i).card * ((k : ℚ) - 3) ≤
      ∑ q ∈ forcedDoubles i, profileGain q (t q) := by
    calc
      _ = ∑ _q ∈ forcedDoubles i, ((k : ℚ) - 3) := by simp <;> ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro q hq
        have hh := (site_other_cost q (t q) (hchange q (Finset.mem_union_right _ hq))).1
        have her := forcedDoubles_errors i q hq
        unfold profileGain
        rw [her]
        norm_num
        linarith
  rw [Finset.sum_union (forced_disjoint i)]
  have hcard : (forcedSingles (H := H) (M := M) i).card * ((k : ℚ) - 2) +
      (forcedDoubles (H := H) (M := M) i).card * ((k : ℚ) - 3) = instanceGap k H M := by
    rw [forcedSingles_card, forcedDoubles_card]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    unfold instanceGap
    ring
  linarith

theorem forced_profile_lower (hk : 3 ≤ k) (i : Fin k) (t : Support k H M → Fin 4)
    (hchange : ∀ q ∈ forcedSingles i ∪ forcedDoubles i, t q ≠ truth q) :
    instanceOpt k H M + instanceGap k H M ≤ profileCost t := by
  have hwindow := forced_window_lower hk i t hchange
  have htotal : (∑ q ∈ forcedSingles i ∪ forcedDoubles i, profileGain q (t q)) ≤
      ∑ q, profileGain q (t q) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro q _ _
    exact sub_nonneg.mpr (site_profile_nonneg_gain hk q (t q))
  rw [profile_decomposition]
  linarith

theorem first_profile_attains (hk : 3 ≤ k) (i₀ : Fin k) (h₀ : i₀.val = 0) :
    profileCost (fun q : Support k H M => ballot q i₀) =
      instanceOpt k H M + instanceGap k H M := by
  let E := forcedSingles (H := H) (M := M) i₀
  let F := forcedDoubles (H := H) (M := M) i₀
  have he : (∑ q ∈ E, profileGain q (ballot q i₀)) = E.card * ((k : ℚ) - 2) := by
    calc
      _ = ∑ _q ∈ E, ((k : ℚ) - 2) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hchange := (first_ballot_changes q i₀ h₀).mpr (Finset.mem_union_left _ hq)
        have hcost := changed_ballot_cost q i₀ hchange
        have herr := forcedSingles_errors i₀ q hq
        simp only [profileGain, hcost, herr, Nat.cast_one]
        ring
      _ = _ := by simp <;> ring
  have hf : (∑ q ∈ F, profileGain q (ballot q i₀)) = F.card * ((k : ℚ) - 3) := by
    calc
      _ = ∑ _q ∈ F, ((k : ℚ) - 3) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hchange := (first_ballot_changes q i₀ h₀).mpr (Finset.mem_union_right _ hq)
        have hcost := changed_ballot_cost q i₀ hchange
        have herr := forcedDoubles_errors i₀ q hq
        simp only [profileGain, hcost, herr, Nat.cast_ofNat]
        ring
      _ = _ := by simp <;> ring
  have hsum : (∑ q : Support k H M, profileGain q (ballot q i₀)) =
      ∑ q ∈ E ∪ F, profileGain q (ballot q i₀) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have hsame : ballot q i₀ = truth q := by
      by_contra h
      exact hq ((first_ballot_changes q i₀ h₀).mp h)
    simp [profileGain, hsame]
  rw [profile_decomposition, hsum, Finset.sum_union (forced_disjoint i₀), he, hf]
  dsimp [E,F]
  rw [forcedSingles_card, forcedDoubles_card]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  unfold instanceGap
  ring

theorem forced_profile_strict (hk : 4 ≤ k) (i : Fin k) (t : Support k H M → Fin 4)
    (hchange : ∀ q ∈ forcedSingles i ∪ forcedDoubles i, t q ≠ truth q)
    (q₀ : Support k H M) (houtside : q₀ ∉ forcedSingles i ∪ forcedDoubles i)
    (h₀ : t q₀ ≠ truth q₀) :
    instanceOpt k H M + instanceGap k H M < profileCost t := by
  have hwindow := forced_window_lower (by omega) i t hchange
  have hpositive : 0 < profileGain q₀ (t q₀) :=
    sub_pos.mpr (site_profile_positive_gain hk q₀ (t q₀) h₀)
  have htotal : (∑ q ∈ insert q₀ (forcedSingles i ∪ forcedDoubles i), profileGain q (t q)) ≤
      ∑ q, profileGain q (t q) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro q _ _
    exact sub_nonneg.mpr (site_profile_nonneg_gain (by omega) q (t q))
  rw [Finset.sum_insert houtside] at htotal
  rw [profile_decomposition]
  linarith

theorem equality_first_table (hk : 4 ≤ k) (i₀ : Fin k) (hi₀ : i₀.val = 0)
    (t : Support k H M → Fin 4)
    (hforced : ∀ q ∈ forcedSingles i₀ ∪ forcedDoubles i₀, t q = ballot q i₀)
    (heq : profileCost t = instanceOpt k H M + instanceGap k H M) :
    t = fun q => ballot q i₀ := by
  have hchange : ∀ q ∈ forcedSingles i₀ ∪ forcedDoubles i₀, t q ≠ truth q := by
    intro q hq
    rw [hforced q hq]
    exact (first_ballot_changes q i₀ hi₀).mpr hq
  funext q
  by_cases hq : q ∈ forcedSingles i₀ ∪ forcedDoubles i₀
  · exact hforced q hq
  · have hsame : ballot q i₀ = truth q := by
      by_contra h
      exact hq ((first_ballot_changes q i₀ hi₀).mp h)
    by_contra h
    have hdiff : t q ≠ truth q := by simpa [hsame] using h
    have hstrict := forced_profile_strict hk i₀ t hchange q hq hdiff
    rw [heq] at hstrict
    exact lt_irrefl _ hstrict

end AstralRatio
