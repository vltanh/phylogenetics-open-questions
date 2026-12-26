import SwitchingPruning.Network

namespace SwitchingPruning

open scoped BigOperators

variable {n m : ℕ} (G : CubicGraph n m)

theorem selected_preserves_tag (f : Fin m → Bool) (a : Fin n) (u v : Node n m)
    (h : SelectedArc G f u v) (hu : tag G f u = some a) : tag G f v = some a := by
  cases u <;> cases v <;> simp_all [SelectedArc, Arc, tag]

theorem walk_preserves_tag (f : Fin m → Bool) (a : Fin n) {u v : Node n m}
    (h : Walk (SelectedArc G f) u v) : tag G f u = some a → tag G f v = some a := by
  induction h with
  | nil => exact id
  | cons huv _ ih =>
    intro hu
    exact ih (selected_preserves_tag G f a _ _ huv hu)

theorem owner_incident (f : Fin m → Bool) (e : Fin m) :
    G.tail e = owner G f e ∨ G.head e = owner G f e := by
  cases h : f e <;> simp [owner, endpoint, h]

/-- This statement is about actual directed paths in the constructed switching. -/
theorem mark_reaches_leaf (f : Fin m → Bool) (v : Fin n) (e : Fin m) :
    Walk (SelectedArc G f) (.mark v) (.leaf e) ↔ owner G f e = v := by
  constructor
  · intro h
    have ht := walk_preserves_tag G f v h rfl
    simpa only [tag, Option.some.injEq] using ht
  · intro hv
    have hinc : G.tail e = v ∨ G.head e = v := by simpa only [hv] using owner_incident G f e
    obtain ⟨j, hj⟩ := (G.incidence v e).mpr hinc
    have hport : SelectedArc G f (portParent v j) (.retic e) := by
      refine ⟨?_, ?_⟩
      · simpa only [hj] using port_arc G v j
      · simpa only [hv] using tag_portParent G f v j
    have hleaf : SelectedArc G f (.retic e) (.leaf e) := by
      simp [SelectedArc, Arc]
    have hlast : Walk (SelectedArc G f) (.retic e) (.leaf e) :=
      .cons hleaf (.nil _)
    by_cases hj0 : j = 0
    · subst j
      exact .cons (by simpa [portParent] using hport) hlast
    · have hb : SelectedArc G f (.branch v) (.retic e) := by
        simpa only [portParent, if_neg hj0] using hport
      have hbranch : SelectedArc G f (.mark v) (.branch v) := by
        simp [SelectedArc, Arc]
      exact .cons hbranch (.cons hb hlast)

theorem mark_live_iff (f : Fin m → Bool) (v : Fin n) :
    Live (SelectedArc G f) (taxonLeaves n m) (.mark v) ↔ ∃ e, owner G f e = v := by
  constructor
  · rintro ⟨l, ⟨e, rfl⟩, hp⟩
    exact ⟨e, (mark_reaches_leaf G f v e).mp hp⟩
  · rintro ⟨e, he⟩
    exact ⟨.leaf e, ⟨e, rfl⟩, (mark_reaches_leaf G f v e).mpr he⟩

theorem survivors_eq_used (f : Fin m → Bool) : survivors G f = used G f := by
  classical
  ext v
  simp [survivors, used, mark_live_iff]

theorem survivors_cover (f : Fin m → Bool) : Cover G (survivors G f) := by
  classical
  intro e
  have hmem : owner G f e ∈ used G f := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  rw [← survivors_eq_used] at hmem
  cases he : f e <;> simp_all [owner, endpoint]

/-- A supplied cover may yield a smaller chosen endpoint set. No exact realization
of every redundant cover is assumed or needed. -/
theorem cover_lifts (C : Finset (Fin n)) (hC : Cover G C) :
    ∃ f : Fin m → Bool, survivors G f ⊆ C := by
  classical
  let f : Fin m → Bool := fun e => if G.tail e ∈ C then false else true
  refine ⟨f, ?_⟩
  rw [survivors_eq_used]
  intro v hv
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
  by_cases ht : G.tail e ∈ C
  · simpa [owner, endpoint, f, ht] using ht
  · have hh := (hC e).resolve_left ht
    simpa [owner, endpoint, f, ht] using hh

theorem pruned_independent (f : Fin m → Bool) : Independent G (prunedMarks G f) := by
  classical
  intro e hbad
  have hcover := survivors_cover G f e
  simp only [prunedMarks, Finset.mem_sdiff, Finset.mem_univ, true_and] at hbad
  exact hcover.elim hbad.1 hbad.2

theorem complement_cover (I : Finset (Fin n)) (hI : Independent G I) :
    Cover G (Finset.univ \ I) := by
  classical
  intro e
  by_cases ht : G.tail e ∈ I
  · right
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun hh => hI e ⟨ht, hh⟩
  · left
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using ht

theorem independent_lifts (I : Finset (Fin n)) (hI : Independent G I) :
    ∃ f : Fin m → Bool, I ⊆ prunedMarks G f := by
  classical
  obtain ⟨f, hf⟩ := cover_lifts G (Finset.univ \ I) (complement_cover G I hI)
  refine ⟨f, ?_⟩
  intro v hv
  simp only [prunedMarks, Finset.mem_sdiff, Finset.mem_univ, true_and]
  intro hs
  exact (Finset.mem_sdiff.mp (hf hs)).2 hv

theorem prunes_marked_iff (f : Fin m → Bool) (I : Finset (Fin n)) :
    Prunes (SelectedArc G f) (taxonLeaves n m) (markedSet I) ↔ I ⊆ prunedMarks G f := by
  classical
  constructor
  · intro h v hv
    simp only [prunedMarks, survivors, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_filter, true_and]
    exact h (.mark v) ⟨v, hv, rfl⟩
  · intro h u hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hs := h hv
    simpa only [prunedMarks, survivors, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_filter, true_and] using hs

/-- Complete characterization of sets that can be pruned jointly, quantifying
over ALL network switchings rather than only a chosen parameterization. -/
theorem marked_joint_pruning_iff (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet I)) ↔ Independent G I := by
  classical
  constructor
  · rintro ⟨E, hE, hp⟩
    obtain ⟨f, rfl⟩ := (all_switchings G hn E).mp hE
    have hs := (prunes_marked_iff G f I).mp hp
    intro e he
    exact pruned_independent G f e ⟨hs he.1, hs he.2⟩
  · intro hI
    obtain ⟨f, hf⟩ := independent_lifts G I hI
    exact ⟨SelectedArc G f, selected_is_switching G hn f,
      (prunes_marked_iff G f I).mpr hf⟩

theorem each_mark_prunable (hn : 2 ≤ n) (v : Fin n) :
    ∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m) (markedSet {v}) := by
  apply (marked_joint_pruning_iff G hn {v}).mpr
  intro e he
  simp only [Finset.mem_singleton] at he
  exact G.no_loop e (he.1.trans he.2.symm)

theorem adjacent_marks_not_jointly_prunable (hn : 2 ≤ n) (e : Fin m) :
    ¬∃ E : Node n m → Node n m → Prop,
      IsSwitching G hn E ∧ Prunes E (taxonLeaves n m)
        (markedSet {G.tail e, G.head e}) := by
  intro h
  have hind := (marked_joint_pruning_iff G hn {G.tail e, G.head e}).mp h
  exact hind e ⟨by simp, by simp⟩

theorem weight_mono {n : ℕ} (w : Fin n → ℕ) {A B : Finset (Fin n)} (h : A ⊆ B) :
    weight w A ≤ weight w B := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem weight_unit {n : ℕ} (C : Finset (Fin n)) : weight (fun _ => 1) C = C.card := by
  simp [weight]

/-- Identity-budget reduction, valid for every nonnegative integer marker weight. -/
theorem survival_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    SurvivalFeasible G w k ↔ CoverFeasible G w k := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨survivors G f, survivors_cover G f, hf⟩
  · rintro ⟨C, hC, hk⟩
    obtain ⟨f, hf⟩ := cover_lifts G C hC
    exact ⟨f, (weight_mono w hf).trans hk⟩

theorem pruning_budget_iff (w : Fin n → ℕ) (k : ℕ) :
    PruningFeasible G w k ↔ IndependentFeasible G w k := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨prunedMarks G f, pruned_independent G f, hf⟩
  · rintro ⟨I, hI, hk⟩
    obtain ⟨f, hf⟩ := independent_lifts G I hI
    exact ⟨f, hk.trans (weight_mono w hf)⟩

theorem minimum_survival_eq_cover (w : Fin n → ℕ) (k : ℕ) :
    IsLeast {q | ∃ f : Fin m → Bool, weight w (survivors G f) = q} k ↔
      IsLeast {q | ∃ C : Finset (Fin n), Cover G C ∧ weight w C = q} k := by
  constructor
  · rintro ⟨⟨f, hf⟩, hmin⟩
    refine ⟨⟨survivors G f, survivors_cover G f, hf⟩, ?_⟩
    rintro q ⟨C, hC, rfl⟩
    obtain ⟨g, hg⟩ := cover_lifts G C hC
    exact (hmin ⟨g, rfl⟩).trans (weight_mono w hg)
  · rintro ⟨⟨C, hC, hweight⟩, hmin⟩
    obtain ⟨f, hf⟩ := cover_lifts G C hC
    have hlo : k ≤ weight w (survivors G f) := hmin ⟨_, survivors_cover G f, rfl⟩
    have hhi : weight w (survivors G f) ≤ k := by
      rw [← hweight]
      exact weight_mono w hf
    refine ⟨⟨f, Nat.le_antisymm hhi hlo⟩, ?_⟩
    rintro q ⟨g, rfl⟩
    exact hmin ⟨_, survivors_cover G g, rfl⟩

theorem maximum_pruning_eq_independent (w : Fin n → ℕ) (k : ℕ) :
    IsGreatest {q | ∃ f : Fin m → Bool, weight w (prunedMarks G f) = q} k ↔
      IsGreatest {q | ∃ I : Finset (Fin n), Independent G I ∧ weight w I = q} k := by
  constructor
  · rintro ⟨⟨f, hf⟩, hmax⟩
    refine ⟨⟨prunedMarks G f, pruned_independent G f, hf⟩, ?_⟩
    rintro q ⟨I, hI, rfl⟩
    obtain ⟨g, hg⟩ := independent_lifts G I hI
    exact (weight_mono w hg).trans (hmax ⟨g, rfl⟩)
  · rintro ⟨⟨I, hI, hweight⟩, hmax⟩
    obtain ⟨f, hf⟩ := independent_lifts G I hI
    have hhi : weight w (prunedMarks G f) ≤ k := hmax ⟨_, pruned_independent G f, rfl⟩
    have hlo : k ≤ weight w (prunedMarks G f) := by
      rw [← hweight]
      exact weight_mono w hf
    refine ⟨⟨f, Nat.le_antisymm hhi hlo⟩, ?_⟩
    rintro q ⟨g, rfl⟩
    exact hmax ⟨_, pruned_independent G g, rfl⟩

/-- No approximation loss in either direction; p/q may encode any nonnegative
rational factor. This finite inequality does not assume an external optimum. -/
theorem survival_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * weight w (survivors G f) ≤ p * z) ↔
      ∃ C : Finset (Fin n), Cover G C ∧ q * weight w C ≤ p * z := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, survivors_cover G f, hf⟩
  · rintro ⟨C, hC, hk⟩
    obtain ⟨f, hf⟩ := cover_lifts G C hC
    exact ⟨f, (Nat.mul_le_mul_left q (weight_mono w hf)).trans hk⟩

theorem pruning_ratio_transfer (w : Fin n → ℕ) (p q z : ℕ) :
    (∃ f : Fin m → Bool, q * z ≤ p * weight w (prunedMarks G f)) ↔
      ∃ I : Finset (Fin n), Independent G I ∧ q * z ≤ p * weight w I := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, pruned_independent G f, hf⟩
  · rintro ⟨I, hI, hk⟩
    obtain ⟨f, hf⟩ := independent_lifts G I hI
    exact ⟨f, hk.trans (Nat.mul_le_mul_left p (weight_mono w hf))⟩

theorem reticulation_visible (hn : 2 ≤ n) (e : Fin m) :
    ¬Walk (AvoidArc (Arc G) {Node.retic e}) (rootNode hn) (.leaf e) := by
  intro hp
  obtain ⟨u, _, hu⟩ := hp.last (by simp [rootNode])
  have he : u = .retic e := (arc_leaf_parent G u e).mp hu.1
  exact hu.2.1 (by simp [he])

end SwitchingPruning
