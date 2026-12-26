import AnchoredCycle.Defs

open scoped List

namespace AnchoredCycle

variable {α : Type*}

theorem between_mono {l m : List α} {t : Triple α}
    (h : Between l t) (hs : l <+ m) : Between m t := by
  rcases h with h | h
  · exact Or.inl (h.trans hs)
  · exact Or.inr (h.trans hs)

theorem occurs_frontier_sublist {n : Cactus α} {g : Grove α}
    (h : Occurs n g) : frontier n <+ groveFrontier g := by
  induction h with
  | head => exact List.sublist_append_left _ _
  | tail h ih => exact ih.trans (List.sublist_append_right _ _)

theorem portPick_sublist {g : Grove α} {s : List α}
    (h : PortPick g s) : s <+ groveFrontier g := by
  induction h with
  | nil => exact List.nil_sublist _
  | skip h ih => exact ih.trans (List.sublist_append_right _ _)
  | take ha h ih =>
    simpa only [List.singleton_append, groveFrontier] using (List.singleton_sublist.mpr ha).append ih

/-- The frontier theorem is proved from the literal fork/cycle restriction
constructors; no hypothesis asserts that the frontier preserves the data. -/
theorem displayed_implies_between {n : Cactus α} {t : Triple α}
    (h : Displays n t) : Between (frontier n) t := by
  induction h with
  | forkLeft h ih => exact between_mono ih (List.sublist_append_left _ _)
  | forkRight h ih => exact between_mono ih (List.sublist_append_right _ _)
  | cycleInside ho h ih => exact between_mono ih (occurs_frontier_sublist ho)
  | cycleForward hp => exact Or.inl (portPick_sublist hp)
  | cycleReverse hp => exact Or.inr (portPick_sublist hp)

@[simp] theorem leafGrove_frontier (l : List α) : groveFrontier (leafGrove l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa only [leafGrove, groveFrontier, frontier, List.singleton_append] using congrArg (List.cons a) ih

@[simp] theorem singleCycle_frontier (l : List α) : frontier (singleCycle l) = l :=
  leafGrove_frontier l

@[simp] theorem leafGrove_length (l : List α) : groveLength (leafGrove l) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [leafGrove, groveLength, ih]

theorem leafGrove_wellFormed (l : List α) : GroveWellFormed (leafGrove l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (.leaf a) ih

theorem singleCycle_wellFormed (l : List α) (hl : 2 ≤ l.length) :
    WellFormed (singleCycle l) := by
  apply WellFormed.cycle (leafGrove_wellFormed l)
  simpa using hl

theorem sublist_portPick {l s : List α} (h : s <+ l) : PortPick (leafGrove l) s := by
  induction h with
  | slnil => exact .nil
  | cons a h ih => exact .skip ih
  | cons_cons a h ih => exact .take (by simp [frontier]) ih

theorem singleCycle_displays_iff (l : List α) (t : Triple α) :
    Displays (singleCycle l) t ↔ Between l t := by
  constructor
  · intro h
    simpa using displayed_implies_between h
  · intro h
    rcases h with h | h
    · exact .cycleForward (sublist_portPick h)
    · exact .cycleReverse (sublist_portPick h)

theorem singleCycle_on [DecidableEq α] {U : Finset α} {l : List α}
    (hn : l.Nodup) (hU : l.toFinset = U) (hsize : 3 ≤ U.card) :
    On U (singleCycle l) := by
  have hlen : l.length = U.card := by
    rw [← hU, List.toFinset_card_of_nodup hn]
  exact ⟨singleCycle_wellFormed l (by omega), by simpa using hn, by simpa using hU⟩

/-- Every rooted binary cactus has a single-cycle completion which displays
all its anchored four-cycles, on exactly the same non-anchor leaf set. -/
theorem single_cycle_normal_form [DecidableEq α] {U : Finset α}
    (n : Cactus α) (hn : On U n) (hsize : 3 ≤ U.card) :
    On U (singleCycle (frontier n)) ∧
    ∀ t : Triple α, Displays n t → Displays (singleCycle (frontier n)) t := by
  refine ⟨singleCycle_on hn.2.1 hn.2.2 hsize, ?_⟩
  intro t ht
  exact (singleCycle_displays_iff _ _).mpr (displayed_implies_between ht)

/-- Exact feasible-set equivalence. A witnessing order gives the actual cycle
of leaf ports, and a witnessing cactus gives its recursively constructed frontier. -/
theorem compatibility_iff_betweenness [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (hsize : 3 ≤ U.card) :
    (∃ n : Cactus α, On U n ∧ ∀ t ∈ F, Displays n t) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ ∀ t ∈ F, Between l t) := by
  constructor
  · rintro ⟨n, hn, hF⟩
    exact ⟨frontier n, hn.2.1, hn.2.2,
      fun t ht => displayed_implies_between (hF t ht)⟩
  · rintro ⟨l, hl, hU, hF⟩
    exact ⟨singleCycle l, singleCycle_on hl hU hsize,
      fun t ht => (singleCycle_displays_iff l t).mpr (hF t ht)⟩

theorem networkScore_le_frontier (F : Finset (Triple α)) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (n : Cactus α) :
    networkScore F w n ≤ orderScore F w (frontier n) := by
  classical
  unfold networkScore orderScore
  apply Finset.sum_le_sum
  intro t ht
  by_cases hd : Displays n t
  · have hb := displayed_implies_between hd
    simp [hd, hb]
  · by_cases hb : Between (frontier n) t
    · simpa [hd, hb] using hw t ht
    · simp [hd, hb]

theorem singleCycle_score (F : Finset (Triple α)) (w : Triple α → ℚ) (l : List α) :
    networkScore F w (singleCycle l) = orderScore F w l := by
  classical
  unfold networkScore orderScore
  apply Finset.sum_congr rfl
  intro t _
  by_cases hb : Between l t
  · simp [singleCycle_displays_iff, hb]
  · simp [singleCycle_displays_iff, hb]

/-- Equality of all score thresholds gives exact optimum equality and preserves
any multiplicative or additive approximation guarantee for nonnegative weights. -/
theorem weighted_threshold_equivalence [DecidableEq α]
    (U : Finset α) (F : Finset (Triple α)) (w : Triple α → ℚ)
    (hw : ∀ t ∈ F, 0 ≤ w t) (hsize : 3 ≤ U.card) (v : ℚ) :
    (∃ n : Cactus α, On U n ∧ v ≤ networkScore F w n) ↔
    (∃ l : List α, l.Nodup ∧ l.toFinset = U ∧ v ≤ orderScore F w l) := by
  constructor
  · rintro ⟨n, hn, hv⟩
    exact ⟨frontier n, hn.2.1, hn.2.2, hv.trans (networkScore_le_frontier F w hw n)⟩
  · rintro ⟨l, hl, hU, hv⟩
    refine ⟨singleCycle l, singleCycle_on hl hU hsize, ?_⟩
    simpa only [singleCycle_score] using hv

end AnchoredCycle
