import TripleGain.TreeRows

namespace TripleGain

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

theorem inl_mem_selected (x : X) (S : Finset X) (B : Finset Y) :
    Sum.inl x ∈ selected S B ↔ x ∈ S := by
  simp [selected, Finset.mem_image]

theorem inr_mem_selected (y : Y) (S : Finset X) (B : Finset Y) :
    Sum.inr y ∈ selected S B ↔ y ∈ B := by
  simp [selected, Finset.mem_image]

theorem selected_card (S : Finset X) (B : Finset Y) :
    (selected S B).card = S.card + B.card := by
  have hd : Disjoint (S.image (Sum.inl : X → Sum X Y))
      (B.image (Sum.inr : Y → Sum X Y)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz'
    cases he
  rw [selected, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective S Sum.inl_injective,
    Finset.card_image_of_injective B Sum.inr_injective]

theorem hit_lift_left (C S : Finset X) (B : Finset Y) :
    Hit (C.image Sum.inl) (selected S B) ↔ Hit C S := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hc, hs⟩ := Finset.mem_inter.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, (inl_mem_selected x S B).mp hs⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨hc, hs⟩ := Finset.mem_inter.mp hx
    exact ⟨Sum.inl x, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hc, rfl⟩, (inl_mem_selected x S B).mpr hs⟩⟩

theorem hit_lift_right (C B : Finset Y) (S : Finset X) :
    Hit (C.image Sum.inr) (selected S B) ↔ Hit C B := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hc, hs⟩ := Finset.mem_inter.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨y, Finset.mem_inter.mpr ⟨hy, (inr_mem_selected y S B).mp hs⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨hc, hb⟩ := Finset.mem_inter.mp hy
    exact ⟨Sum.inr y, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨y, hc, rfl⟩, (inr_mem_selected y S B).mpr hb⟩⟩

theorem crosses_lift_left (C S : Finset X) (B : Finset Y) (hB : B.Nonempty) :
    Crosses (C.image Sum.inl) (selected S B) ↔ Hit C S := by
  constructor
  · intro h
    exact (hit_lift_left C S B).mp h.1
  · intro h
    refine ⟨(hit_lift_left C S B).mpr h, ?_⟩
    intro hsub
    obtain ⟨b, hb⟩ := hB
    have hh := hsub ((inr_mem_selected b S B).mpr hb)
    simpa only [Finset.mem_image, Sum.inl_ne_inr, and_false, exists_false] using hh

theorem crosses_lift_right (C B : Finset Y) (S : Finset X) (hS : S.Nonempty) :
    Crosses (C.image Sum.inr) (selected S B) ↔ Hit C B := by
  constructor
  · intro h
    exact (hit_lift_right C B S).mp h.1
  · intro h
    refine ⟨(hit_lift_right C B S).mpr h, ?_⟩
    intro hsub
    obtain ⟨s, hs⟩ := hS
    have hh := hsub ((inl_mem_selected s S B).mpr hs)
    simpa only [Finset.mem_image, Sum.inr_ne_inl, and_false, exists_false] using hh

theorem cutValue_append (es fs : Cuts X) (A : Finset X) :
    cutValue (es ++ fs) A = cutValue es A + cutValue fs A := by
  induction es with
  | nil => simp [cutValue]
  | cons e es ih =>
    rcases e with ⟨C, w⟩
    simp only [List.cons_append, cutValue, ih]
    ring

open scoped Classical in
theorem cutValue_lift_left (es : Cuts X) (S : Finset X) (B : Finset Y)
    (hB : B.Nonempty) :
    cutValue (liftLeft es) (selected S B) = rootedValue es S := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨C, w⟩
    change (if Crosses (C.image Sum.inl) (selected S B) then w else 0) +
      cutValue (liftLeft es) (selected S B) =
      (if Hit C S then w else 0) + rootedValue es S
    rw [crosses_lift_left C S B hB, ih]

open scoped Classical in
theorem cutValue_lift_right (es : Cuts Y) (S : Finset X) (B : Finset Y)
    (hS : S.Nonempty) :
    cutValue (liftRight es) (selected S B) = rootedValue es B := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨C, w⟩
    change (if Crosses (C.image Sum.inr) (selected S B) then w else 0) +
      cutValue (liftRight es) (selected S B) =
      (if Hit C B then w else 0) + rootedValue es B
    rw [crosses_lift_right C B S hS, ih]

/-- Literal edge-cut identity. The base and anchor labels are disjoint by type;
    nonempty selection on both sides is essential. -/
theorem anchor_padding [Fintype X] (es : Cuts X) (fs : Cuts Y)
    (S : Finset X) (B : Finset Y) (hS : S.Nonempty) (hB : B.Nonempty)
    (H r : ℝ) :
    cutValue (liftLeft es ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-r)]) (selected S B) =
      rootedValue es S + rootedValue fs B + H-r := by
  have hc : Crosses (Finset.univ.image Sum.inl) (selected S B) := by
    apply (crosses_lift_left Finset.univ S B hB).mpr
    simpa only [Hit, Finset.univ_inter] using hS
  rw [cutValue_append, cutValue_append, cutValue_lift_left es S B hB,
    cutValue_lift_right fs S B hS]
  simp only [cutValue, if_pos hc]
  ring

theorem base_binary : BinaryHierarchy baseHierarchy := by unfold BinaryHierarchy; decide +kernel
theorem alternate_binary : BinaryHierarchy alternateHierarchy := by unfold BinaryHierarchy; decide +kernel

theorem distinct_hierarchies : baseHierarchy ≠ alternateHierarchy := by decide

theorem distinguishing_cluster :
    ({1,2} : Finset (Fin 5)) ∈ baseHierarchy ∧
    ({1,2} : Finset (Fin 5)) ∉ alternateHierarchy := by decide

theorem base_cuts_match (h : Fin 4 → ℝ) :
    ((baseCuts h).map Prod.fst).toFinset ∪ {Finset.univ} = baseHierarchy := by
  simp only [baseCuts, List.map_cons, List.map_nil]
  decide +kernel

theorem alternate_cuts_match (h : Fin 4 → ℝ) :
    ((alternateCuts h).map Prod.fst).toFinset ∪ {Finset.univ} = alternateHierarchy := by
  simp only [alternateCuts, List.map_cons, List.map_nil]
  decide +kernel

theorem base_positive : ∀ e ∈ baseCuts baseHeights, 0 < e.2 := by
  norm_num [baseCuts, baseHeights]

theorem alternate_positive : ∀ e ∈ alternateCuts alternateHeights, 0 < e.2 := by
  norm_num [alternateCuts, alternateHeights]

theorem base_cut_rows (h : Fin 4 → ℝ) (i : Fin 4) :
    cutValue (baseCuts h) (observedTriple i) = baseEval 2 h i := by
  fin_cases i <;>
    simp (config := { decide := true }) [cutValue, baseCuts, observedTriple, Crosses, Hit, baseEval] <;> ring

theorem literal_base_injective :
    Function.Injective (fun h : Fin 4 → ℝ =>
      fun i : Fin 4 => cutValue (baseCuts h) (observedTriple i)) := by
  intro h g he
  apply baseEval_injective 2 (by norm_num) (by norm_num)
  funext i
  have hi := congrFun he i
  simpa only [base_cut_rows] using hi

theorem alternate_cut_rows (h : Fin 4 → ℝ) (i : Fin 4) :
    cutValue (alternateCuts h) (observedTriple i) = alternateEval 2 h i := by
  fin_cases i <;>
    simp (config := { decide := true }) [cutValue, alternateCuts, observedTriple, Crosses, Hit, alternateEval] <;> ring

theorem base_rooted_rows (h : Fin 4 → ℝ) (i : Fin 4) :
    rootedValue (baseCuts h) (observedTriple i) = h 3 + baseEval 1 h i := by
  fin_cases i <;>
    norm_num [rootedValue, baseCuts, observedTriple, Hit, baseEval] <;> ring

theorem alternate_rooted_rows (h : Fin 4 → ℝ) (i : Fin 4) :
    rootedValue (alternateCuts h) (observedTriple i) = h 3 + alternateEval 1 h i := by
  fin_cases i <;>
    norm_num [rootedValue, alternateCuts, observedTriple, Hit, alternateEval] <;> ring

theorem base_rooted_zero (h : Fin 4 → ℝ) :
    rootedValue (baseCuts h) {0} = h 3 := by
  norm_num [rootedValue, baseCuts, Hit]

theorem alternate_rooted_zero (h : Fin 4 → ℝ) :
    rootedValue (alternateCuts h) {0} = h 3 := by
  norm_num [rootedValue, alternateCuts, Hit]

theorem base_equidistant (h : Fin 4 → ℝ) (x : Fin 5) :
    rootedValue (baseCuts h) {x} = h 3 := by
  fin_cases x <;> norm_num [rootedValue, baseCuts, Hit] <;> ring

theorem alternate_equidistant (h : Fin 4 → ℝ) (x : Fin 5) :
    rootedValue (alternateCuts h) {x} = h 3 := by
  fin_cases x <;> norm_num [rootedValue, alternateCuts, Hit] <;> ring

theorem observedTriple_nonempty (i : Fin 4) : (observedTriple i).Nonempty := by
  fin_cases i <;> decide

theorem observedTriple_card (i : Fin 4) : (observedTriple i).card = 3 := by
  fin_cases i <;> decide

theorem padded_card (B : Finset Y) (i : Fin 4) :
    (selected (observedTriple i) B).card = 3 + B.card := by
  rw [selected_card, observedTriple_card]

/-- Four actual induced subtree weights agree on two different positive binary
    hierarchies. This assertion uses cut sums, not merely supplied row vectors. -/
theorem literal_counterexample :
    BinaryHierarchy baseHierarchy ∧ BinaryHierarchy alternateHierarchy ∧
    baseHierarchy ≠ alternateHierarchy ∧
    (∀ e ∈ baseCuts baseHeights, 0 < e.2) ∧
    (∀ e ∈ alternateCuts alternateHeights, 0 < e.2) ∧
    (∀ i : Fin 4, cutValue (baseCuts baseHeights) (observedTriple i) =
      cutValue (alternateCuts alternateHeights) (observedTriple i)) := by
  refine ⟨base_binary, alternate_binary, distinct_hierarchies,
    base_positive, alternate_positive, ?_⟩
  intro i
  rw [base_cut_rows, alternate_cut_rows]
  exact congrFun (base_counterexample_values 2) i

theorem padded_base_rows (fs : Cuts Y) (B : Finset Y) (hB : B.Nonempty)
    (H : ℝ) (h : Fin 4 → ℝ) (i : Fin 4) :
    cutValue (liftLeft (baseCuts h) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-h 3)])
      (selected (observedTriple i) B) =
      H + rootedValue fs B + baseEval 1 h i := by
  rw [anchor_padding (baseCuts h) fs (observedTriple i) B
    (observedTriple_nonempty i) hB H (h 3), base_rooted_rows]
  ring

theorem padded_alternate_rows (fs : Cuts Y) (B : Finset Y) (hB : B.Nonempty)
    (H : ℝ) (h : Fin 4 → ℝ) (i : Fin 4) :
    cutValue (liftLeft (alternateCuts h) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-h 3)])
      (selected (observedTriple i) B) =
      H + rootedValue fs B + alternateEval 1 h i := by
  rw [anchor_padding (alternateCuts h) fs (observedTriple i) B
    (observedTriple_nonempty i) hB H (h 3), alternate_rooted_rows]
  ring

theorem padded_counterexample (fs : Cuts Y) (B : Finset Y) (hB : B.Nonempty)
    (H : ℝ) (i : Fin 4) :
    cutValue (liftLeft (baseCuts baseHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-baseHeights 3)])
      (selected (observedTriple i) B) =
    cutValue (liftLeft (alternateCuts alternateHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-alternateHeights 3)])
      (selected (observedTriple i) B) := by
  rw [padded_base_rows fs B hB, padded_alternate_rows fs B hB]
  rw [congrFun (base_counterexample_values 1) i]

theorem calibration_counterexample (fs : Cuts Y) (B : Finset Y) (hB : B.Nonempty)
    (S : Finset (Fin 5)) (hS : S ⊆ {0}) (H : ℝ) :
    cutValue (liftLeft (baseCuts baseHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-baseHeights 3)]) (selected S B) =
    cutValue (liftLeft (alternateCuts alternateHeights) ++ liftRight fs ++
      [(Finset.univ.image Sum.inl, H-alternateHeights 3)]) (selected S B) := by
  have hr : rootedValue (baseCuts baseHeights) S =
      rootedValue (alternateCuts alternateHeights) S := by
    rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
    · norm_num [rootedValue, baseCuts, alternateCuts, Hit]
    · rw [base_rooted_zero, alternate_rooted_zero]
      norm_num [baseHeights, alternateHeights]
  simp only [cutValue_append,
    cutValue_lift_left (baseCuts baseHeights) S B hB,
    cutValue_lift_left (alternateCuts alternateHeights) S B hB, hr]
  rfl

/-- The full-data calibration theorem is an explicit injectivity hypothesis.
    It is not introduced as an axiom or concealed in the conclusion. -/
theorem calibrated_injective {C D : Type*} (calibrate : C → D)
    (hcal : Function.Injective calibrate) (constant : C → ℝ) :
    Function.Injective (fun x : C × (Fin 4 → ℝ) =>
      (calibrate x.1, fun i => constant x.1 + baseEval 1 x.2 i)) := by
  rintro ⟨c, h⟩ ⟨c', h'⟩ heq
  have hc : c = c' := hcal (congrArg Prod.fst heq)
  subst c'
  have hf := congrArg Prod.snd heq
  have hb : baseEval 1 h = baseEval 1 h' := by
    funext i
    have hi := congrFun hf i
    exact add_left_cancel hi
  have hh : h = h' := baseEval_injective 1 (by norm_num) (by norm_num) hb
  subst h'
  rfl

/-- The structural padding theorem plus an explicit external calibration
    hypothesis gives injectivity for the literal extended cut families. -/
theorem padded_calibrated_injective {C D : Type*} (calibrate : C → D)
    (hcal : Function.Injective calibrate) (rootHeight : C → ℝ)
    (anchorCuts : C → Cuts Y) (B : Finset Y) (hB : B.Nonempty) :
    Function.Injective (fun x : C × (Fin 4 → ℝ) =>
      (calibrate x.1, fun i : Fin 4 =>
        cutValue (liftLeft (baseCuts x.2) ++ liftRight (anchorCuts x.1) ++
          [(Finset.univ.image Sum.inl, rootHeight x.1-x.2 3)])
          (selected (observedTriple i) B))) := by
  intro x y he
  apply calibrated_injective calibrate hcal
    (fun c => rootHeight c + rootedValue (anchorCuts c) B)
  apply Prod.ext
  · have hf := congrArg Prod.fst he
    exact hf
  · funext i
    have hi := congrFun (congrArg Prod.snd he) i
    dsimp only at hi
    rw [padded_base_rows (anchorCuts x.1) B hB,
      padded_base_rows (anchorCuts y.1) B hB] at hi
    exact hi

end TripleGain
