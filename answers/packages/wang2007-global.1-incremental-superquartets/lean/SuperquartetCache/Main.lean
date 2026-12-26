import SuperquartetCache.Defs

namespace SuperquartetCache

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem survivors_subset (S : Finset α) (x : Move α) : survivors S x ⊆ S := by
  exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)

theorem survivors_subset_after (S : Finset α) (x : Move α) :
    survivors S x ⊆ after S x := by
  exact Finset.subset_insert _ _

/-- The exact aggregate matrix after one merge, by removing and adding quartets. -/
theorem incremental_exact (w : Weight α) (S : Finset α) (x : Move α) :
    update w S x (aggregate w S) = aggregate w (after S x) := by
  funext p
  have hold : quartets (survivors S x) ⊆ quartets S :=
    Finset.powersetCard_mono (survivors_subset S x)
  have hnew : quartets (survivors S x) ⊆ quartets (after S x) :=
    Finset.powersetCard_mono (survivors_subset_after S x)
  simp only [update, destroyed, born, aggregate,
    Finset.sum_sdiff_eq_sub hold, Finset.sum_sdiff_eq_sub hnew]
  ring

/-- The source confidence value, not just the ranking, is preserved. -/
theorem confidence_exact (w : Weight α) (S : Finset α) (x : Move α) (p : Finset α) :
    confidence (after S x) (update w S x (aggregate w S)) p =
      confidence (after S x) (aggregate w (after S x)) p := by
  rw [incremental_exact]

theorem best_pairs_exact (w : Weight α) (S : Finset α) (x : Move α) (p : Finset α) :
    IsBest (after S x) (update w S x (aggregate w S)) p ↔
      IsBest (after S x) (aggregate w (after S x)) p := by
  rw [incremental_exact]

/-- Every deterministic selector, including argmax with a fixed tie rule, agrees. -/
theorem greedy_trace_exact (w : Weight α) (pick : Chooser α) (fuel : ℕ) (S : Finset α) :
    incrementalChoices w pick fuel S (aggregate w S) = fullChoices w pick fuel S := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
      simp only [incrementalChoices, fullChoices]
      rw [incremental_exact, ih]

theorem survivors_card (S : Finset α) (x : Move α)
    (hl : x.left ∈ S) (hr : x.right ∈ S) (hne : x.left ≠ x.right) :
    (survivors S x).card = S.card - 2 := by
  have hr' : x.right ∈ S.erase x.left :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, hr⟩
  simp only [survivors, Finset.card_erase_of_mem hr', Finset.card_erase_of_mem hl]
  omega

theorem destroyed_card (S : Finset α) (x : Move α) :
    (destroyed S x).card = S.card.choose 4 - (survivors S x).card.choose 4 := by
  have h : quartets (survivors S x) ⊆ quartets S :=
    Finset.powersetCard_mono (survivors_subset S x)
  rw [destroyed, Finset.card_sdiff_of_subset h]
  simp only [quartets, Finset.card_powersetCard]

/-- Birth means a quartet containing the fresh component; no other quartet is rescored. -/
theorem born_membership (S : Finset α) (x : Move α) (hf : x.fresh ∉ survivors S x)
    (q : Finset α) :
    q ∈ born S x ↔ q ⊆ after S x ∧ q.card = 4 ∧ x.fresh ∈ q := by
  simp only [born, quartets, Finset.mem_sdiff, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hq, hc⟩, hn⟩
    refine ⟨hq, hc, ?_⟩
    by_contra hnot
    apply hn
    refine ⟨?_, hc⟩
    intro z hz
    have hz' : z = x.fresh ∨ z ∈ survivors S x :=
      Finset.mem_insert.mp (hq hz)
    rcases hz' with hzf | hzr
    · exact False.elim (hnot (hzf ▸ hz))
    · exact hzr
  · rintro ⟨hq, hc, hmem⟩
    refine ⟨⟨hq, hc⟩, ?_⟩
    rintro ⟨hsub, _⟩
    exact hf (hsub hmem)

theorem born_card (S : Finset α) (x : Move α) (hf : x.fresh ∉ survivors S x) :
    (born S x).card = (survivors S x).card.choose 3 := by
  have hsubset : quartets (survivors S x) ⊆ quartets (after S x) :=
    Finset.powersetCard_mono (survivors_subset_after S x)
  rw [born, Finset.card_sdiff_of_subset hsubset]
  simp only [quartets, Finset.card_powersetCard, after, Finset.card_insert_of_notMem hf]
  rw [Nat.choose_succ_succ, Nat.add_sub_cancel]

/-- A birth cannot have been evaluated when every old key used older components. -/
theorem born_not_previously_seen (S U : Finset α) (x : Move α)
    (hf : x.fresh ∉ U) (hSU : S ⊆ U) (q : Finset α) (hq : q ∈ born S x) :
    ¬q ⊆ U := by
  have hfs : x.fresh ∉ survivors S x := by
    intro h
    exact hf (hSU ((survivors_subset S x) h))
  have hmem := ((born_membership S x hfs q).mp hq).2.2
  intro hsub
  exact hf (hsub hmem)

/-- A direct Pascal-identity proof of the shifted hockey-stick sum. -/
theorem shifted_hockey (t k : ℕ) :
    (∑ j ∈ Finset.range t, (j + k).choose k) = (t + k).choose (k + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      have h : t + 1 + k = (t + k) + 1 := by omega
      rw [h, Nat.choose_succ_succ]
      exact Nat.add_comm _ _

theorem full_calls_closed (t : ℕ) : fullCalls t = (t + 5).choose 5 := by
  simpa [fullCalls, Nat.add_assoc] using shifted_hockey (t + 1) 4

theorem birth_calls_closed (t : ℕ) :
    birthCalls t = (t + 4).choose 4 + (t + 3).choose 4 := by
  rw [birthCalls, shifted_hockey]

theorem death_calls_closed (t : ℕ) : deathCalls t + 1 = birthCalls t := by
  induction t with
  | zero => norm_num [deathCalls, birthCalls]
  | succ t ih =>
      simp only [deathCalls, Finset.sum_range_succ] at ih ⊢
      rw [birth_calls_closed] at ih ⊢
      have h1 : t + 1 + 4 = (t + 4) + 1 := by omega
      have h2 : t + 1 + 3 = t + 4 := by omega
      rw [h1, h2]
      have h4 : (t + 4 + 1).choose 4 = (t + 4).choose 3 + (t + 4).choose 4 := Nat.choose_succ_succ _ _
      have h3 : (t + 4).choose 4 = (t + 3).choose 3 + (t + 3).choose 4 := Nat.choose_succ_succ _ _
      have h2' : (t + 4).choose 3 = (t + 3).choose 2 + (t + 3).choose 3 := Nat.choose_succ_succ _ _
      omega

theorem recompute_calls_closed (t : ℕ) :
    recomputeCalls t = 2 * birthCalls t - 1 := by
  have h := death_calls_closed t
  unfold recomputeCalls
  omega

/-- An entirely local identity for the number of removed quartets. -/
theorem destroyed_pascal_count (m : ℕ) :
    (m + 2).choose 4 - m.choose 4 = (m + 1).choose 3 + m.choose 3 := by
  have h1 : (m + 2).choose 4 = (m + 1).choose 3 + (m + 1).choose 4 := Nat.choose_succ_succ _ _
  have h2 : (m + 1).choose 4 = m.choose 3 + m.choose 4 := Nat.choose_succ_succ _ _
  omega

end SuperquartetCache
