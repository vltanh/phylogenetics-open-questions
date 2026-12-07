module

public import YangExactTriples.Main

@[expose] public section

open scoped BigOperators

namespace YangExactTriplesChallenge

private theorem each_count_le_total (n : Counts) (i : Cherry) : n i ≤ total n :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)

private theorem count_le_max (n : Counts) (i : Cherry) : n i ≤ maxCherry n := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem max_is_count (n : Counts) : ∃ i : Cherry, maxCherry n = n i := by
  unfold maxCherry
  rcases max_choice (n 0) (max (n 1) (n 2)) with h | h
  · exact ⟨0, h⟩
  · rcases max_choice (n 1) (n 2) with h' | h'
    · exact ⟨1, h.trans h'⟩
    · exact ⟨2, h.trans h'⟩

theorem star_profile_positive (n₀ m : ℕ) : 0 < starProfile n₀ m := by
  let a := max (1 / 4 : ℝ) ((n₀ : ℝ) / (n₀ + m))
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left _ _)
  have hf : 0 < a ^ n₀ := pow_pos ha _
  change 0 < a ^ n₀ * ((1-a)/3)^0 * ((1-a)/3)^(m-0)
  simp only [pow_zero, mul_one, Nat.sub_zero]
  cases m with
  | zero => simpa using hf
  | succ m =>
    have hdenom : (0 : ℝ) < n₀ + (Nat.succ m : ℕ) := by positivity
    have han : a < 1 := max_lt (by norm_num) (by
      apply (div_lt_iff₀ hdenom).2
      have hm : (0 : ℝ) < (Nat.succ m : ℕ) := by positivity
      linarith)
    exact mul_pos hf (pow_pos (div_pos (sub_pos.mpr han) (by norm_num)) _)

private theorem exact_profile_positive (n₀ m h : ℕ) : 0 < exactProfile n₀ m h := by
  unfold exactProfile
  exact (star_profile_positive n₀ m).trans_le (le_max_left _ _)

theorem profile_order_from_optimization (n₀ m : ℕ)
    (hopt : ∀ h ≤ m,
      IsGreatest {z : ℝ | ∃ p : SitePoint, inTriangle p ∧ z = score n₀ m h p}
        (exactProfile n₀ m h)) :
    MonotoneOn (exactProfile n₀ m) (Set.Iic m) := by
  intro h hh k hk hhk
  obtain ⟨p, hp, hv⟩ := (hopt h hh).1
  exact hv ▸ (chart_likelihood_order n₀ m h k p hp hhk hk).trans
    ((hopt k hk).2 ⟨p, hp, rfl⟩)

theorem named_ratio_order (n₀ : ℕ) (i : Cherry) (old new : Counts)
    (htotal : total old = total new) (hfavored : old i ≤ new i)
    (hrivals : ∀ j ≠ i, new j ≤ old j)
    (hmono : MonotoneOn (exactProfile n₀ (total old)) (Set.Iic (total old))) :
    ratio n₀ (some i) new ≤ ratio n₀ (some i) old := by
  let f := exactProfile n₀ (total old)
  have hf (j : ℕ) : 0 < f j := exact_profile_positive _ _ _
  have horder : f (old i) ≤ f (new i) :=
    hmono (each_count_le_total old i) (htotal.symm ▸ each_count_le_total new i) hfavored
  obtain ⟨j, hj⟩ := max_is_count new
  obtain ⟨k, hk⟩ := max_is_count old
  have hbound : ∀ u, f (old u) ≤ f (maxCherry old) := fun u =>
    hmono (each_count_le_total old u) (hk.symm ▸ each_count_le_total old k) (count_le_max old u)
  unfold ratio
  dsimp only
  rw [← htotal, hj]
  change f (new j) / f (new i) ≤ f (maxCherry old) / f (old i)
  by_cases hij : j = i
  · subst j
    rw [div_self (hf _).ne']
    exact (one_le_div (hf _)).mpr (hbound i)
  · have hterm : f (new j) ≤ f (old j) :=
      hmono (htotal.symm ▸ each_count_le_total new j) (each_count_le_total old j) (hrivals j hij)
    exact (div_le_div_of_nonneg_right (hterm.trans (hbound j)) (hf _).le).trans
      (div_le_div_of_nonneg_left (hf _).le (hf _) horder)

private noncomputable def pairedProbability (i : Cherry) (u v : ℝ) (a b : Cherry) : ℝ :=
  if a = b then if a = i then u else (1-v)/2
  else if b = i then (v-u)/2 else 0

private theorem paired_nonnegative (i : Cherry) (u v : ℝ) (a b : Cherry)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : 0 ≤ pairedProbability i u v a b := by
  unfold pairedProbability
  split_ifs <;> first | assumption | linarith

private theorem paired_row (i : Cherry) (u v : ℝ) (a : Cherry) :
    ∑ b, pairedProbability i u v a b = cherryProb u i a := by
  fin_cases i <;> fin_cases a <;>
    norm_num [Fin.sum_univ_three, pairedProbability, cherryProb] <;> ring

private theorem paired_column (i : Cherry) (u v : ℝ) (b : Cherry) :
    ∑ a, pairedProbability i u v a b = cherryProb v i b := by
  fin_cases i <;> fin_cases b <;>
    norm_num [Fin.sum_univ_three, pairedProbability, cherryProb] <;> ring

private theorem word_coupling {m : ℕ} (i : Cherry) (u v : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (event : Labels m → ℝ)
    (hevent : ∀ old new : Labels m, (∀ k, new k = old k ∨ new k = i) → event new ≤ event old) :
    (∑ w, event w * wordWeight v i w) ≤ ∑ w, event w * wordWeight u i w := by
  classical
  let joint (old new : Labels m) := ∏ k, pairedProbability i u v (old k) (new k)
  have hrow (w : Labels m) : ∑ z, joint w z = wordWeight u i w := by
    unfold joint wordWeight
    rw [← Fintype.prod_sum]
    simp only [paired_row]
  have hcol (w : Labels m) : ∑ z, joint z w = wordWeight v i w := by
    unfold joint wordWeight
    rw [← Fintype.prod_sum (fun (k : Fin m) (a : Cherry) => pairedProbability i u v a (w k))]
    simp only [paired_column]
  simp_rw [← hrow, ← hcol, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun old _ => Finset.sum_le_sum (fun new _ => ?_))
  by_cases hs : ∀ k, new k = old k ∨ new k = i
  · exact mul_le_mul_of_nonneg_right (hevent old new hs)
      (Finset.prod_nonneg (fun k _ => paired_nonnegative i u v _ _ hu huv hv))
  · push_neg at hs
    obtain ⟨k, h₁, h₂⟩ := hs
    have hzero : joint old new = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [pairedProbability, Ne.symm h₁, h₂])
    simp [hzero]

theorem named_tail_antitone_of_profile_order (n₀ m : ℕ) (i : Cherry) (t u v : ℝ)
    (hu : (1 : ℝ) / 3 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hmono : MonotoneOn (exactProfile n₀ m) (Set.Iic m)) :
    conditionalTail n₀ m i v (some i) t ≤ conditionalTail n₀ m i u (some i) t := by
  classical
  let event (w : Labels m) : ℝ := if t ≤ ratio n₀ (some i) (countOn w) then 1 else 0
  have hmono_event (old new : Labels m) (hs : ∀ k, new k = old k ∨ new k = i) :
      event new ≤ event old := by
    have hcount : countOn old i ≤ countOn new i := by
      apply Finset.card_le_card
      intro k hk
      have hki := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs k).elim (fun h => h.trans hki) id⟩
    have hrivals (j : Cherry) (hji : j ≠ i) : countOn new j ≤ countOn old j := by
      apply Finset.card_le_card
      intro k hk
      have hkj := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((hs k).resolve_right (fun h => hji (hkj.symm.trans h))).symm.trans hkj⟩
    have htotal : total (countOn old) = total (countOn new) := by rw [total_countOn, total_countOn]
    have hr := named_ratio_order n₀ i (countOn old) (countOn new) htotal hcount hrivals
      (by simpa only [total_countOn] using hmono)
    by_cases hnew : t ≤ ratio n₀ (some i) (countOn new)
    · simp [event, hnew, hnew.trans hr]
    · simp [event, hnew]
      split_ifs <;> norm_num
  have hc := word_coupling i u v ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans hu) huv hv event hmono_event
  simp only [event, ite_mul, one_mul, zero_mul] at hc
  exact hc

theorem uniformly_valid_cherry_of_profile_order (n₀ m : ℕ) (i : Cherry) (u α : ℝ)
    (hu : (1 : ℝ) / 3 ≤ u) (hv : u ≤ 1) (ha : 0 ≤ α)
    (hmono : MonotoneOn (exactProfile n₀ m) (Set.Iic m)) :
    rejectMass n₀ m i u (some i) α ≤ α := by
  classical
  rw [rejectMass, ← Finset.sum_filter]
  let rejected := Finset.univ.filter (fun w : Labels m => pValue n₀ (some i) (countOn w) ≤ α)
  change (∑ w ∈ rejected, wordWeight u i w) ≤ α
  by_cases h : rejected.Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image rejected (fun w => ratio n₀ (some i) (countOn w)) h
    have hsub : rejected ⊆ Finset.univ.filter
        (fun v : Labels m => ratio n₀ (some i) (countOn w) ≤ ratio n₀ (some i) (countOn v)) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin v hv⟩
    have hle : (∑ w ∈ rejected, wordWeight u i w) ≤
        conditionalTail n₀ m i u (some i) (ratio n₀ (some i) (countOn w)) := by
      rw [conditionalTail, ← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro v _ _
      unfold wordWeight
      apply Finset.prod_nonneg
      intro k _
      unfold cherryProb
      split_ifs <;> linarith
    have hstep := named_tail_antitone_of_profile_order n₀ m i (ratio n₀ (some i) (countOn w))
      (1 / 3) u le_rfl hu hv hmono
    have hsame : conditionalTail n₀ m i (1/3) (some i) (ratio n₀ (some i) (countOn w)) =
        conditionalTail n₀ m 0 (1/3) (some i) (ratio n₀ (some i) (countOn w)) := by
      rw [uniform_tail_count, uniform_tail_count]
    have hw₀ : pValue n₀ (some i) (countOn w) ≤ α := (Finset.mem_filter.mp hw).2
    rw [pValue, total_countOn] at hw₀
    exact hle.trans (hstep.trans (hsame.trans_le hw₀))
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    exact ha

end YangExactTriplesChallenge
