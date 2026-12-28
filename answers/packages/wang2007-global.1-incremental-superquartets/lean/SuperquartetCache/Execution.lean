import SuperquartetCache.Adversary

namespace SuperquartetCache

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem after_subset (U S : Finset α) (x : Move α) (hSU : S ⊆ U) :
    after S x ⊆ insert x.fresh U := by
  apply Finset.insert_subset_insert
  exact Finset.Subset.trans (survivors_subset S x) hSU

theorem legal_after_card (U S : Finset α) (x : Move α) (xs : List (Move α))
    (h : LegalRun U S (x :: xs)) (hc : S.card = xs.length + 5) :
    (after S x).card = xs.length + 4 := by
  rcases h with ⟨hSU, hl, hr, hne, hf, _⟩
  have hfs : x.fresh ∉ survivors S x := by
    intro hm
    exact hf (hSU ((survivors_subset S x) hm))
  rw [after, Finset.card_insert_of_notMem hfs, survivors_card S x hl hr hne, hc]
  omega

/-- The actual cardinalities along a valid run equal the original full-query sum. -/
theorem actual_full_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualFullCost S xs = fullCalls xs.length := by
  induction xs generalizing U S with
  | nil => simp [actualFullCost, fullCalls, quartets, hc]
  | cons x xs ih =>
      have hc0 : S.card = xs.length + 5 := by simpa using hc
      have hc' := legal_after_card U S x xs h hc0
      have htail := h.2.2.2.2.2
      rw [actualFullCost, ih (insert x.fresh U) (after S x) htail hc']
      simp only [quartets, Finset.card_powersetCard, hc0, List.length_cons,
        fullCalls, Finset.sum_range_succ]
      rw [show xs.length + 1 + 4 = xs.length + 5 from rfl]
      omega

theorem actual_new_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualNewCost S xs = (xs.length + 3).choose 4 := by
  induction xs generalizing U S with
  | nil => norm_num [actualNewCost]
  | cons x xs ih =>
      have hc0 : S.card = xs.length + 5 := by simpa using hc
      have hc' := legal_after_card U S x xs h hc0
      rcases h with ⟨hSU, hl, hr, hne, hf, htail⟩
      have hfs : x.fresh ∉ survivors S x := by
        intro hm
        exact hf (hSU ((survivors_subset S x) hm))
      rw [actualNewCost, born_card S x hfs, survivors_card S x hl hr hne, hc0]
      rw [ih (insert x.fresh U) (after S x) htail hc']
      have hsub : xs.length + 5 - 2 = xs.length + 3 := by omega
      rw [hsub]
      have hp := Nat.choose_succ_succ (xs.length + 3) 3
      simpa [Nat.add_assoc] using hp.symm

theorem actual_cache_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualCacheCost S xs = birthCalls xs.length := by
  rw [actualCacheCost, actual_new_cost U S xs h hc, birth_calls_closed]
  simp [quartets, hc]

theorem actual_death_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualDeathCost S xs = deathCalls xs.length := by
  induction xs generalizing U S with
  | nil => simp [actualDeathCost, deathCalls]
  | cons x xs ih =>
      have hc0 : S.card = xs.length + 5 := by simpa using hc
      have hc' := legal_after_card U S x xs h hc0
      rcases h with ⟨hSU, hl, hr, hne, hf, htail⟩
      rw [actualDeathCost, destroyed_card, survivors_card S x hl hr hne, hc0]
      rw [ih (insert x.fresh U) (after S x) htail hc']
      have hsub : xs.length + 5 - 2 = xs.length + 3 := by omega
      rw [hsub]
      have hdrop := destroyed_pascal_count (xs.length + 3)
      simp only [List.length_cons, deathCalls, Finset.sum_range_succ]
      change (xs.length + 5).choose 4 - (xs.length + 3).choose 4 =
        (xs.length + 4).choose 3 + (xs.length + 3).choose 3 at hdrop
      rw [hdrop, Nat.add_comm]

theorem actual_recompute_cost (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    actualCacheCost S xs + actualDeathCost S xs = 2 * birthCalls xs.length - 1 := by
  rw [actual_cache_cost U S xs h hc, actual_death_cost U S xs h hc]
  exact recompute_calls_closed xs.length

theorem evolve_seen_card (U S : Finset α) (xs : List (Move α))
    (K : Finset (Finset α)) (h : LegalRun U S xs)
    (hK : ∀ q ∈ K, q ⊆ U) :
    (evolveSeen K S xs).card = K.card + actualNewCost S xs := by
  induction xs generalizing U S K with
  | nil => simp [evolveSeen, actualNewCost]
  | cons x xs ih =>
      rcases h with ⟨hSU, hl, hr, hne, hf, htail⟩
      have hdis : Disjoint K (born S x) := by
        apply Finset.disjoint_left.mpr
        intro q hq hb
        exact born_not_previously_seen S U x hf hSU q hb (hK q hq)
      have hK' : ∀ q ∈ K ∪ born S x, q ⊆ insert x.fresh U := by
        intro q hq
        rcases Finset.mem_union.mp hq with hold | hnew
        · exact Finset.Subset.trans (hK q hold) (Finset.subset_insert _ _)
        · have hsub : q ⊆ after S x :=
            (Finset.mem_powersetCard.mp ((Finset.mem_sdiff.mp hnew).1)).1
          exact Finset.Subset.trans hsub (after_subset U S x hSU)
      rw [evolveSeen, ih (insert x.fresh U) (after S x) (K ∪ born S x) htail hK']
      rw [Finset.card_union_of_disjoint hdis, actualNewCost]
      omega

theorem required_keys_card (U S : Finset α) (xs : List (Move α))
    (h : LegalRun U S xs) (hc : S.card = xs.length + 4) :
    (requiredKeys S xs).card = birthCalls xs.length := by
  have hSU : S ⊆ U := by
    cases xs with
    | nil => exact h
    | cons x xs => exact h.1
  have hK : ∀ q ∈ quartets S, q ⊆ U := by
    intro q hq
    exact Finset.Subset.trans ((Finset.mem_powersetCard.mp hq).1) hSU
  rw [requiredKeys, evolve_seen_card U S xs (quartets S) h hK]
  exact actual_cache_cost U S xs h hc

theorem covers_current (asked : Finset (Finset α)) (S : Finset α) (xs : List (Move α))
    (h : CoversStages asked S xs) : quartets S ⊆ asked := by
  cases xs with
  | nil => exact h
  | cons x xs => exact h.1

theorem evolve_seen_subset (asked K : Finset (Finset α)) (S : Finset α)
    (xs : List (Move α)) (hK : K ⊆ asked) (h : CoversStages asked S xs) :
    evolveSeen K S xs ⊆ asked := by
  induction xs generalizing S K with
  | nil => exact hK
  | cons x xs ih =>
      apply ih
      · apply Finset.union_subset hK
        exact Finset.Subset.trans Finset.sdiff_subset (covers_current asked (after S x) xs h.2)
      · exact h.2

/-- A sufficient uniform transcript must have queried every active quartet. -/
theorem determined_covers (asked : Finset (Finset α)) (S p : Finset α)
    (h : DeterminesDecision asked S p) : quartets S ⊆ asked := by
  intro q hq
  by_contra hmiss
  obtain ⟨r, hrq, hrc, hnorm, hagree, hlt⟩ :=
    missing_quartet_changes_decision S q p asked hq hmiss h.1
  have hbest := h.2 (changeOne q r) hnorm hagree
  have hrS : r ∈ S.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.Subset.trans hrq ((Finset.mem_powersetCard.mp hq).1), hrc⟩
  exact (not_lt_of_ge (hbest.2 r hrS)) hlt

theorem determined_stages_cover (asked : Finset (Finset α)) (S : Finset α)
    (xs : List (Move α)) (h : DeterminesStages asked S xs) : CoversStages asked S xs := by
  induction xs generalizing S with
  | nil =>
      obtain ⟨p, hp⟩ := h
      exact determined_covers asked S p hp
  | cons x xs ih =>
      obtain ⟨⟨p, hp⟩, ht⟩ := h
      exact ⟨determined_covers asked S p hp, ih (after S x) ht⟩

/-- Exact lower bound on distinct keys in any transcript determining the complete trace. -/
theorem transcript_lower_bound (U S : Finset α) (xs : List (Move α))
    (asked : Finset (Finset α)) (h : LegalRun U S xs)
    (hc : S.card = xs.length + 4) (hd : DeterminesStages asked S xs) :
    birthCalls xs.length ≤ asked.card := by
  have hcover := determined_stages_cover asked S xs hd
  have hsub : requiredKeys S xs ⊆ asked :=
    evolve_seen_subset asked (quartets S) S xs (covers_current asked S xs hcover) hcover
  rw [← required_keys_card U S xs h hc]
  exact Finset.card_le_card hsub

end SuperquartetCache
