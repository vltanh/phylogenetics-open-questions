import GreedyAnchors.Defs

namespace GreedyAnchors

universe u
variable {V : Type u} {G : Graph V}

/- Theorem 1: a one-column witness satisfies every request when sequences have length at most one. -/
theorem length_one_feasible {α : Type*} (sequences : List (List α)) (F : Set (α × α))
    (hshort : ∀ s, s ∈ sequences → s.length ≤ 1) : FamilyFeasible sequences F := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro s hs
    have hlen := hshort s hs
    cases s with
    | nil => simp
    | cons a rest =>
        cases rest with
        | nil => simp
        | cons b rest =>
            simp only [List.length_cons] at hlen
            omega
  · intro f hf
    rfl

/- Lemma 2: the gadget consists of actual sequences of length one or two. -/
theorem sequence_short (s : SeqId G) : (sequence s).length ≤ 2 := by
  cases s <;> simp [sequence]

theorem requested_crosses_sequences (S : Set V) (f : Fragment G)
    (hf : f ∈ closed S) : owner f.1 ≠ owner f.2 := by
  rcases hf with ⟨e, rfl | rfl⟩ | ⟨v, hv, rfl⟩
  · simp [anchorLeft, owner]
  · simp [anchorRight, owner]
  · simp [vertexFragment, owner]

theorem orderCorrect_iff (c : Site G → ℕ) :
    OrderCorrect c ↔ ∀ e : Incidence G, c (.first e) < c (.second e) := by
  constructor
  · intro h e
    simpa [sequence] using h (.edge e)
  · intro h s
    cases s with
    | left v => simp [sequence]
    | right v => simp [sequence]
    | edge e => simpa [sequence] using h e

theorem threeColumns_bound (S : Set V) (p : Site G) : threeColumns S p ≤ 2 := by
  classical
  cases p <;> simp only [threeColumns] <;> split_ifs <;> omega

theorem threeColumns_order (S : Set V) (hS : Independent G S) :
    OrderCorrect (threeColumns (G := G) S) := by
  classical
  apply (orderCorrect_iff _).2
  intro e
  by_cases ha : e.val.1 ∈ S
  · have hb : e.val.2 ∉ S := by
      intro hb
      exact hS _ ha _ hb e.property
    simp [threeColumns, ha, hb]
  · by_cases hb : e.val.2 ∈ S <;> simp [threeColumns, ha, hb]

theorem threeColumns_satisfies (S : Set V) (f : Fragment G) (hf : f ∈ closed S) :
    Satisfies (threeColumns S) f := by
  classical
  rcases hf with ⟨e, rfl | rfl⟩ | ⟨v, hv, rfl⟩
  · rfl
  · rfl
  · simp [Satisfies, vertexFragment, threeColumns, hv]

/- Theorem 3, constructive direction: the witness uses columns 0, 1, and 2. -/
theorem three_column_realization (S : Set V) (hS : Independent G S) :
    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧
      ∀ f, f ∈ closed S → Satisfies c f := by
  exact ⟨threeColumns S, threeColumns_bound S, threeColumns_order S hS,
    threeColumns_satisfies S⟩

theorem edge_order_of_anchors (c : Site G → ℕ) (hc : OrderCorrect c)
    (ha : ∀ f, f ∈ Anchors G → Satisfies c f) (e : Incidence G) :
    c (.left e.val.1) < c (.right e.val.2) := by
  have hl : c (.left e.val.1) = c (.first e) :=
    ha (anchorLeft e) ⟨e, Or.inl rfl⟩
  have hr : c (.right e.val.2) = c (.second e) :=
    ha (anchorRight e) ⟨e, Or.inr rfl⟩
  rw [hl, hr]
  exact (orderCorrect_iff c).1 hc e

/- Theorem 3: exact characterization, with no omitted higher-order obstructions. -/
theorem feasible_iff_independent (S : Set V) :
    Feasible (closed (G := G) S) ↔ Independent G S := by
  constructor
  · rintro ⟨c, hc, hf⟩ a ha b hb hab
    let e : Incidence G := ⟨(a, b), hab⟩
    let d : Incidence G := ⟨(b, a), G.symm hab⟩
    have hanchors : ∀ f, f ∈ Anchors G → Satisfies c f := by
      intro f h
      exact hf f (Or.inl h)
    have hab' : c (.left a) < c (.right b) :=
      edge_order_of_anchors c hc hanchors e
    have hba' : c (.left b) < c (.right a) :=
      edge_order_of_anchors c hc hanchors d
    have heqa : c (.left a) = c (.right a) :=
      hf (vertexFragment a) (Or.inr ⟨a, ha, rfl⟩)
    have heqb : c (.left b) = c (.right b) :=
      hf (vertexFragment b) (Or.inr ⟨b, hb, rfl⟩)
    omega
  · intro hS
    obtain ⟨c, hbound, hc, hf⟩ := three_column_realization S hS
    exact ⟨c, hc, hf⟩

theorem closed_empty : closed (G := G) (∅ : Set V) = Anchors G := by
  ext f
  simp [closed]

theorem independent_empty : Independent G (∅ : Set V) := by
  intro a ha
  exact False.elim ha

theorem anchors_feasible : Feasible (Anchors G) := by
  rw [← closed_empty]
  exact (feasible_iff_independent _).2 independent_empty

theorem feasible_mono {F H : Set (Fragment G)} (hH : Feasible H) (hFH : F ⊆ H) :
    Feasible F := by
  rcases hH with ⟨c, hc, hh⟩
  exact ⟨c, hc, fun f hf => hh f (hFH hf)⟩

theorem fragmentScan_append (xs ys : List (Fragment G)) (F : Set (Fragment G)) :
    fragmentScan (xs ++ ys) F = fragmentScan ys (fragmentScan xs F) := by
  induction xs generalizing F with
  | nil => rfl
  | cons f fs ih =>
      simpa only [List.cons_append, fragmentScan] using ih (fragmentStep F f)

/- Lemma 4: a jointly feasible input list is accepted in full, in every order. -/
theorem feasible_list_accepted (xs : List (Fragment G)) (F : Set (Fragment G))
    (h : Feasible (F ∪ listSet xs)) :
    fragmentScan xs F = F ∪ listSet xs := by
  classical
  induction xs generalizing F with
  | nil =>
      ext f
      simp [fragmentScan, listSet]
  | cons f fs ih =>
      have hin : insert f F ⊆ F ∪ listSet (f :: fs) := by
        intro z hz
        rcases hz with rfl | hz
        · exact Or.inr (by simp [listSet])
        · exact Or.inl hz
      have hstep : fragmentStep F f = insert f F := by
        simp [fragmentStep, feasible_mono h hin]
      have heq : insert f F ∪ listSet fs = F ∪ listSet (f :: fs) := by
        ext z
        simp only [Set.mem_union, Set.mem_insert_iff, listSet, Set.mem_setOf_eq,
          List.mem_cons]
        tauto
      have hrest : Feasible (insert f F ∪ listSet fs) := by
        rw [heq]
        exact h
      rw [fragmentScan, hstep, ih (insert f F) hrest, heq]

theorem anchor_prefix_accepted (pre : List (Fragment G))
    (hp : listSet pre = Anchors G) :
    fragmentScan pre ∅ = Anchors G := by
  have h : Feasible ((∅ : Set (Fragment G)) ∪ listSet pre) := by
    simpa [hp] using (anchors_feasible (G := G))
  simpa [hp] using feasible_list_accepted pre ∅ h

theorem closed_insert (S : Set V) (v : V) :
    insert (vertexFragment (G := G) v) (closed S) = closed (insert v S) := by
  ext f
  simp only [Set.mem_insert_iff, closed, Set.mem_setOf_eq]
  constructor
  · rintro (rfl | ha | ⟨w, hw, heq⟩)
    · exact Or.inr ⟨v, Or.inl rfl, rfl⟩
    · exact Or.inl ha
    · exact Or.inr ⟨w, Or.inr hw, heq⟩
  · rintro (ha | ⟨w, hw, heq⟩)
    · exact Or.inr (Or.inl ha)
    · rcases hw with rfl | hw
      · exact Or.inl heq
      · exact Or.inr (Or.inr ⟨w, hw, heq⟩)

theorem independent_insert_iff (S : Set V) (v : V) (hS : Independent G S) :
    Independent G (insert v S) ↔ ∀ a, a ∈ S → ¬ G.adj a v := by
  constructor
  · intro h a ha
    exact h a (Or.inr ha) v (Or.inl rfl)
  · intro h a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.loopless _
    · intro hvb
      exact h b hb (G.symm hvb)
    · exact h a ha
    · exact hS a ha b hb

theorem independentStep_independent (S : Set V) (v : V) (hS : Independent G S) :
    Independent G (independentStep G S v) := by
  classical
  unfold independentStep
  split_ifs with h
  · exact (independent_insert_iff S v hS).2 h
  · exact hS

theorem independentScan_independent (order : List V) (S : Set V)
    (hS : Independent G S) : Independent G (independentScan G order S) := by
  induction order generalizing S with
  | nil => exact hS
  | cons v vs ih =>
      exact ih _ (independentStep_independent S v hS)

theorem step_simulation (S : Set V) (v : V) (hS : Independent G S) :
    fragmentStep (closed (G := G) S) (vertexFragment v) = closed (independentStep G S v) := by
  classical
  unfold fragmentStep independentStep
  simp only [closed_insert, feasible_iff_independent, independent_insert_iff S v hS]
  split_ifs <;> rfl

/- Theorem 5, invariant form: the entire current accepted set is simulated. -/
theorem scan_simulation (order : List V) (S : Set V) (hS : Independent G S) :
    fragmentScan (order.map (vertexFragment (G := G))) (closed S) =
      closed (independentScan G order S) := by
  induction order generalizing S with
  | nil => rfl
  | cons v vs ih =>
      simp only [List.map_cons, fragmentScan, independentScan]
      rw [step_simulation S v hS]
      exact ih _ (independentStep_independent S v hS)

theorem vertex_mem_closed (S : Set V) (v : V) :
    vertexFragment (G := G) v ∈ closed S ↔ v ∈ S := by
  constructor
  · rintro (⟨e, h | h⟩ | ⟨w, hw, h⟩)
    · simp [vertexFragment, anchorLeft] at h
    · simp [vertexFragment, anchorRight] at h
    · have hvw : v = w := by simpa [vertexFragment] using h
      simpa [hvw] using hw
  · intro h
    exact Or.inr ⟨v, h, rfl⟩

/- Theorem 5: no pre-installed constraints; the pre is part of the input. -/
theorem full_scan_simulation (pre : List (Fragment G)) (order : List V)
    (hp : listSet pre = Anchors G) :
    fragmentScan (pre ++ order.map (vertexFragment (G := G))) ∅ =
      closed (independentScan G order ∅) := by
  rw [fragmentScan_append, anchor_prefix_accepted pre hp, ← closed_empty]
  exact scan_simulation order ∅ independent_empty

theorem target_equivalence (pre : List (Fragment G)) (order : List V) (target : V)
    (hp : listSet pre = Anchors G) :
    vertexFragment target ∈ fragmentScan (pre ++ order.map (vertexFragment (G := G))) ∅ ↔
      target ∈ independentScan G order ∅ := by
  rw [full_scan_simulation pre order hp]
  exact vertex_mem_closed _ target

theorem mem_anchorsOf (es : List (Incidence G)) (f : Fragment G) :
    f ∈ anchorsOf es ↔ ∃ e, e ∈ es ∧ (f = anchorLeft e ∨ f = anchorRight e) := by
  induction es with
  | nil => simp [anchorsOf]
  | cons e es ih =>
      simp only [anchorsOf, List.mem_cons, ih]
      aesop

theorem anchorPrefix_spec [Fintype V] : listSet (anchorPrefix G) = Anchors G := by
  classical
  ext f
  simp [listSet, anchorPrefix, mem_anchorsOf, incidenceList, Anchors]

theorem anchorsOf_length (es : List (Incidence G)) :
    (anchorsOf es).length = 2 * es.length := by
  induction es with
  | nil => simp [anchorsOf]
  | cons e es ih => simp [anchorsOf, ih, Nat.mul_add] <;> omega

theorem reduction_input_length {n : ℕ} (H : Graph (Fin n)) :
    (reductionInput H).length = 2 * (incidenceList H).length + n := by
  simp [reductionInput, anchorPrefix, anchorsOf_length, canonicalOrder]

theorem reduction_sequence_count {n : ℕ} (H : Graph (Fin n)) :
    (reductionSequences H).length = 2 * n + (incidenceList H).length := by
  simp [reductionSequences, canonicalOrder, two_mul, Nat.add_assoc]

theorem constant_sequence_residue_count {α β : Type*} (xs : List α)
    (f : α → List β) (k : ℕ) (h : ∀ a, (f a).length = k) :
    ((xs.map f).map List.length).sum = k * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, h, ih, Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem reduction_residue_count {n : ℕ} (H : Graph (Fin n)) :
    ((reductionSequences H).map List.length).sum =
      2 * n + 2 * (incidenceList H).length := by
  have hl := constant_sequence_residue_count (canonicalOrder n)
    (fun v => sequence (G := H) (SeqId.left v)) 1 (by intro v; rfl)
  have hr := constant_sequence_residue_count (canonicalOrder n)
    (fun v => sequence (G := H) (SeqId.right v)) 1 (by intro v; rfl)
  have he := constant_sequence_residue_count (incidenceList H)
    (fun e => sequence (SeqId.edge e)) 2 (by intro e; rfl)
  simp only [reductionSequences, List.map_append, List.sum_append]
  rw [hl, hr, he]
  simp [canonicalOrder, two_mul]

/- Theorem 5, closed finite target, with no pre-enumeration premise. -/
theorem canonical_target_equivalence {n : ℕ} (H : Graph (Fin n)) (target : Fin n) :
    vertexFragment target ∈ fragmentScan (reductionInput H) ∅ ↔
      target ∈ independentScan H (canonicalOrder n) ∅ := by
  exact target_equivalence (anchorPrefix H) (canonicalOrder n) target anchorPrefix_spec

theorem anchor_subset_three_columns (F : Set (Fragment G)) (hF : F ⊆ Anchors G) :
    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧
      ∀ f, f ∈ F → Satisfies c f := by
  refine ⟨threeColumns ∅, threeColumns_bound ∅,
    threeColumns_order ∅ independent_empty, ?_⟩
  intro f hf
  exact threeColumns_satisfies ∅ f (Or.inl (hF hf))

theorem full_scan_three_columns (pre : List (Fragment G)) (order : List V)
    (hp : listSet pre = Anchors G) :
    ∃ c : Site G → ℕ, (∀ p, c p ≤ 2) ∧ OrderCorrect c ∧
      ∀ f, f ∈ fragmentScan (pre ++ order.map vertexFragment) ∅ → Satisfies c f := by
  rw [full_scan_simulation pre order hp]
  exact three_column_realization _ (independentScan_independent order ∅ independent_empty)

end GreedyAnchors
