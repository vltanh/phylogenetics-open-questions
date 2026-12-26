module

public import ColourCutCounts.Defs

@[expose] public section

open scoped BigOperators
open ColourCutCounts Finset

namespace ColourCutCountsChallenge

noncomputable section

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem binary_display_iff_legal_cuts (q : Quartet X) (family : Finset (Finset X))
    (htree : ∀ S ∈ family, ∀ T ∈ family, splitCompatible S T)
    (hresolved : (∃ S ∈ family, separates q S) ∨
      (∃ S ∈ family, crosses S q.a q.b ∧ crosses S q.c q.d)) :
    (∃ S ∈ family, separates q S) ↔ ∀ S ∈ family, legal q S := by
  constructor
  · rintro ⟨A, hA, hs⟩ S hS hbad
    have hc := htree A hA S hS
    unfold splitCompatible at hc
    rcases hs with ⟨ha, hb, hc', hd⟩ | ⟨hc', hd, ha, hb⟩
    · rcases hbad.1 with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
      all_goals rcases hbad.2 with ⟨hc'', hd'⟩ | ⟨hd', hc''⟩
      · exact hc ⟨q.a, q.b, q.c, q.d, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc', hc''⟩, ⟨hd, hd'⟩⟩
      · exact hc ⟨q.a, q.b, q.d, q.c, ⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hd, hd'⟩, ⟨hc', hc''⟩⟩
      · exact hc ⟨q.b, q.a, q.c, q.d, ⟨hb, hb'⟩, ⟨ha, ha'⟩, ⟨hc', hc''⟩, ⟨hd, hd'⟩⟩
      · exact hc ⟨q.b, q.a, q.d, q.c, ⟨hb, hb'⟩, ⟨ha, ha'⟩, ⟨hd, hd'⟩, ⟨hc', hc''⟩⟩
    · rcases hbad.1 with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
      all_goals rcases hbad.2 with ⟨hc'', hd'⟩ | ⟨hd', hc''⟩
      · exact hc ⟨q.c, q.d, q.a, q.b, ⟨hc', hc''⟩, ⟨hd, hd'⟩, ⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
      · exact hc ⟨q.d, q.c, q.a, q.b, ⟨hd, hd'⟩, ⟨hc', hc''⟩, ⟨ha, ha'⟩, ⟨hb, hb'⟩⟩
      · exact hc ⟨q.c, q.d, q.b, q.a, ⟨hc', hc''⟩, ⟨hd, hd'⟩, ⟨hb, hb'⟩, ⟨ha, ha'⟩⟩
      · exact hc ⟨q.d, q.c, q.b, q.a, ⟨hd, hd'⟩, ⟨hc', hc''⟩, ⟨hb, hb'⟩, ⟨ha, ha'⟩⟩
  · intro h
    rcases hresolved with hs | ⟨S, hS, hbad⟩
    · exact hs
    · exact (h S hS hbad).elim

theorem crossed_colour_polynomial (q : Quartet X) (S : Finset X) :
    (crossedPolynomial q S = 0 ↔ legal q S) ∧
    (crossedPolynomial q S = 1 ↔ ¬legal q S) := by
  by_cases ha : q.a ∈ S <;> by_cases hb : q.b ∈ S <;>
    by_cases hc : q.c ∈ S <;> by_cases hd : q.d ∈ S <;>
    norm_num [crossedPolynomial, bit, legal, crosses, ha, hb, hc, hd]

private theorem powerset_filter_subset (S T : Finset X) (hT : T ⊆ S) :
    S.powerset.filter (fun A => A ⊆ T) = T.powerset := by
  ext A
  simp only [mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.trans hT, h⟩⟩

private theorem alternating_supersets (S U : Finset X) (hU : U ⊆ S) :
    (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℤ) ^ (S.card - T.card)) =
      if U = S then 1 else 0 := by
  calc
    _ = ∑ A ∈ (S \ U).powerset, (-1 : ℤ) ^ A.card := by
      refine sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
      · intro T hT
        exact mem_powerset.mpr (sdiff_subset_sdiff_right S (mem_filter.mp hT).2)
      · intro T hT R hR he
        have ht := mem_powerset.mp (mem_filter.mp hT).1
        have hr := mem_powerset.mp (mem_filter.mp hR).1
        have hc := congrArg (fun V : Finset X => S \ V) he
        simpa only [Finset.sdiff_sdiff_eq_self ht, Finset.sdiff_sdiff_eq_self hr] using hc
      · intro A hA
        have ha := mem_powerset.mp hA
        have haS : A ⊆ S := ha.trans sdiff_subset
        have hu : U ⊆ S \ A := by
          intro x hx
          exact mem_sdiff.mpr ⟨hU hx, fun ha' => (mem_sdiff.mp (ha ha')).2 hx⟩
        exact ⟨S \ A, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hu⟩,
          Finset.sdiff_sdiff_eq_self haS⟩
      · intro T hT
        have ht := mem_powerset.mp (mem_filter.mp hT).1
        rw [card_sdiff, inter_eq_left.mpr ht]
    _ = _ := by
      have heq : S \ U = ∅ ↔ U = S :=
        ⟨fun h => subset_antisymm hU (sdiff_eq_empty_iff_subset.mp h), fun h => by simp [h]⟩
      simp only [sum_powerset_neg_one_pow_card, heq]

private theorem mobius_union_expansion (S : Finset X) (value : Finset X → Finset X → ℤ) :
    mobiusAt (fun T => ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, value A B) S =
      ∑ A ∈ S.powerset, ∑ B ∈ S.powerset, if A ∪ B = S then value A B else 0 := by
  let term (T A B : Finset X) :=
    if A ∪ B ⊆ T then (-1 : ℤ) ^ (S.card - T.card) * value A B else 0
  unfold mobiusAt
  calc
    _ = ∑ T ∈ S.powerset, ∑ A ∈ S.powerset, ∑ B ∈ S.powerset, term T A B := by
      apply sum_congr rfl
      intro T hT
      have hsub := mem_powerset.mp hT
      rw [mul_sum, ← powerset_filter_subset S T hsub, sum_filter]
      apply sum_congr rfl
      intro A _
      dsimp [term]
      by_cases hA : A ⊆ T
      · rw [ite_eq_left hA, mul_sum]
        conv_lhs => rw [sum_filter]
        apply sum_congr rfl
        intro B _
        simp [union_subset_iff, hA]
      · simp [union_subset_iff, hA]
    _ = ∑ A ∈ S.powerset, ∑ B ∈ S.powerset, ∑ T ∈ S.powerset, term T A B := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro A hA
      apply sum_congr rfl
      intro B hB
      dsimp [term]
      rw [← sum_filter, ← sum_mul, alternating_supersets S (A ∪ B)
        (union_subset (mem_powerset.mp hA) (mem_powerset.mp hB))]
      split <;> simp_all

private theorem expand_rank_product (f : Finset X → ℤ) (k : ℕ) (T : Finset X)
    (hempty : f ∅ = 0) :
    layerProduct f k T =
      ∑ A ∈ T.powerset, ∑ B ∈ T.powerset,
        if A.card + B.card = k then f A * f B else 0 := by
  let term (j : ℕ) (A B : Finset X) :=
    if A.card = j then if B.card = k - j then f A * f B else 0 else 0
  unfold layerProduct
  calc
    _ = ∑ j ∈ Icc 1 (k - 1), ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, term j A B := by
      apply sum_congr rfl
      intro j _
      simp only [rankedZeta, sum_filter]
      rw [sum_mul]
      simp only [mul_sum]
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro B _
      by_cases ha : A.card = j <;> by_cases hb : B.card = k - j <;> simp [term, ha, hb]
    _ = ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, ∑ j ∈ Icc 1 (k - 1), term j A B := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro B _
      simp only [term, sum_ite_eq, mem_Icc]
      by_cases hA : A = ∅
      · simp [hA, hempty]
      · by_cases hB : B = ∅
        · simp [hB, hempty]
        · have hApos := card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hA)
          have hBpos := card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hB)
          by_cases hsum : A.card + B.card = k
          · have hab : B.card = k - A.card := by omega
            have hmem : 1 ≤ A.card ∧ A.card ≤ k - 1 := by omega
            rw [ite_eq_left hsum, ite_eq_left hmem, ite_eq_left hab]
          · by_cases hmem : 1 ≤ A.card ∧ A.card ≤ k - 1
            · have hab : B.card ≠ k - A.card := by omega
              rw [ite_eq_right hsum, ite_eq_left hmem, ite_eq_right hab]
            · rw [ite_eq_right hmem, ite_eq_right hsum]

theorem rank_layer_counts_disjoint_joins (f : Finset X → ℤ) (S : Finset X)
    (hempty : f ∅ = 0) (_hsize : 2 ≤ S.card) :
    mobiusAt (layerProduct f S.card) S =
      ∑ A ∈ S.powerset, f A * f (S \ A) := by
  have hexpand : layerProduct f S.card = fun T =>
      ∑ A ∈ T.powerset, ∑ B ∈ T.powerset,
        if A.card + B.card = S.card then f A * f B else 0 :=
    funext (fun T => expand_rank_product f S.card T hempty)
  rw [hexpand, mobius_union_expansion]
  apply sum_congr rfl
  intro A hA
  have ha := mem_powerset.mp hA
  have hterm (B : Finset X) :
      (if A ∪ B = S then (if A.card + B.card = S.card then f A * f B else 0) else 0) =
        if B = S \ A then f A * f B else 0 := by
    by_cases hb : B = S \ A
    · subst B
      have hu := union_sdiff_of_subset ha
      have hc := card_union_of_disjoint (disjoint_sdiff : Disjoint A (S \ A))
      rw [hu] at hc
      simp [hu, hc.symm]
    · by_cases hu : A ∪ B = S
      · have hc : A.card + B.card ≠ S.card := by
          intro heq
          have hm := card_union_add_card_inter A B
          rw [hu, heq] at hm
          have hd : Disjoint A B :=
            disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
          have hs := union_sdiff_cancel_left hd
          rw [hu] at hs
          exact hb hs.symm
        simp [hu, hc, hb]
      · simp [hu, hb]
  rw [sum_congr rfl (fun B _ => hterm B), sum_ite_eq', ite_eq_left (mem_powerset.mpr sdiff_subset)]

private theorem labels_nonempty (t : Hierarchy X) : t.labels.Nonempty := by
  induction t with
  | leaf x => exact ⟨x, by simp [Hierarchy.labels]⟩
  | join left right hl _ => exact hl.mono subset_union_left

private theorem enumerate_sound (allow : Finset X → Bool) (fuel : ℕ)
    (S : Finset X) (t : Hierarchy X) (ht : t ∈ enumerate allow fuel S) :
    t.labels = S ∧ t.valid allow := by
  induction fuel generalizing S t with
  | zero => simp [enumerate] at ht
  | succ fuel ih =>
    rw [enumerate] at ht
    split at ht
    · rename_i hsize
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      have hm : v ∈ S := mem_toList.mp hv
      obtain ⟨u, rfl⟩ := card_eq_one.mp hsize
      simp only [mem_singleton] at hm
      exact ⟨by simp [Hierarchy.labels, hm], trivial⟩
    · split at ht
      · rename_i ha
        obtain ⟨A, hA, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨left, hleft, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨right, hright, rfl⟩ := List.mem_map.mp ht
        have hsub := mem_powerset.mp (mem_filter.mp (mem_toList.mp hA)).1
        obtain ⟨hel, hvl⟩ := ih A left hleft
        obtain ⟨her, hvr⟩ := ih (S \ A) right hright
        have hUnion := union_sdiff_of_subset hsub
        exact ⟨by simp [Hierarchy.labels, hel, her, hUnion], by
          simp only [Hierarchy.valid, hel, her, hUnion]
          exact ⟨disjoint_sdiff, ha, hvl, hvr⟩⟩
      · simp at ht

private theorem enumerate_complete (allow : Finset X → Bool) (t : Hierarchy X)
    (ht : t.valid allow) (fuel : ℕ) (hf : t.labels.card ≤ fuel) :
    t ∈ enumerate allow fuel t.labels := by
  induction t generalizing fuel with
  | leaf x =>
    cases fuel with
    | zero => simp [Hierarchy.labels] at hf
    | succ fuel => simp [Hierarchy.labels, enumerate]
  | join left right ihl ihr =>
    obtain ⟨hd, ha, hvl, hvr⟩ := ht
    have hcard : (left.labels ∪ right.labels).card = left.labels.card + right.labels.card :=
      card_union_of_disjoint hd
    have hleft := card_pos.mpr (labels_nonempty left)
    have hright := card_pos.mpr (labels_nonempty right)
    simp only [Hierarchy.labels] at hf ⊢
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : (left.labels ∪ right.labels).card ≠ 1 := by omega
      rw [enumerate, ite_eq_right hne, ite_eq_left ha]
      apply List.mem_flatMap.mpr
      refine ⟨left.labels, ?_, ?_⟩
      · exact mem_toList.mpr (mem_filter.mpr
          ⟨mem_powerset.mpr subset_union_left, labels_nonempty left,
            by simpa only [union_sdiff_cancel_left hd] using labels_nonempty right⟩)
      · rw [union_sdiff_cancel_left hd]
        exact List.mem_flatMap.mpr ⟨left, ihl hvl fuel (by omega),
          List.mem_map.mpr ⟨right, ihr hvr fuel (by omega), rfl⟩⟩

private theorem enumerate_empty (allow : Finset X → Bool) (fuel : ℕ) :
    enumerate allow fuel ∅ = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    cases h : allow ∅ <;> simp [enumerate, h]

private theorem child_card_less (S A : Finset X)
    (hm : A ∈ S.powerset.filter (fun A => A.Nonempty ∧ (S \ A).Nonempty)) :
    A.card < S.card ∧ (S \ A).card < S.card := by
  obtain ⟨hs, hA, hB⟩ := mem_filter.mp hm
  have hsub := mem_powerset.mp hs
  have h := card_union_of_disjoint (disjoint_sdiff : Disjoint A (S \ A))
  rw [union_sdiff_of_subset hsub] at h
  have h1 := card_pos.mpr hA
  have h2 := card_pos.mpr hB
  omega

private theorem enumerate_stable (allow : Finset X → Bool) (fuel other : ℕ)
    (S : Finset X) (hf : S.card ≤ fuel) (ho : S.card ≤ other) :
    enumerate allow fuel S = enumerate allow other S := by
  induction fuel generalizing other S with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    simp [enumerate_empty]
  | succ fuel ih =>
    cases other with
    | zero =>
      have h : S = ∅ := card_eq_zero.mp (by omega)
      subst S
      simp [enumerate_empty]
    | succ other =>
      by_cases hone : S.card = 1
      · simp [enumerate, hone]
      · by_cases hallow : allow S = true
        · rw [enumerate, enumerate, ite_eq_right hone, ite_eq_right hone,
            ite_eq_left hallow, ite_eq_left hallow]
          apply List.flatMap_congr
          intro A hA
          have hcards := child_card_less S A (mem_toList.mp hA)
          rw [ih other A (by omega) (by omega),
            ih other (S \ A) (by omega) (by omega)]
        · simp [enumerate, hone, hallow]

theorem enumerate_valid (allow : Finset X → Bool) (S : Finset X)
    (t : Hierarchy X) :
    t ∈ enumerate allow S.card S ↔ t.labels = S ∧ t.valid allow := by
  refine ⟨enumerate_sound allow S.card S t, ?_⟩
  rintro ⟨rfl, h⟩
  exact enumerate_complete allow t h t.labels.card le_rfl

theorem ordered_count_split (allow : Finset X → Bool) (S : Finset X)
    (hsize : 2 ≤ S.card) :
    count allow S = (if allow S then
      ∑ A ∈ S.powerset.filter (fun A => A.Nonempty ∧ (S \ A).Nonempty),
        count allow A * count allow (S \ A) else 0) := by
  cases hc : S.card with
  | zero => omega
  | succ fuel =>
    have hne : S.card ≠ 1 := by omega
    unfold count
    rw [hc, enumerate, ite_eq_right hne]
    by_cases hallow : allow S = true
    · rw [ite_eq_left hallow, ite_eq_left hallow, List.length_flatMap, sum_map_toList]
      apply sum_congr rfl
      intro A hA
      have hcards := child_card_less S A hA
      rw [List.length_flatMap, enumerate_stable allow fuel A.card A (by omega) le_rfl,
        enumerate_stable allow fuel (S \ A).card (S \ A) (by omega) le_rfl]
      simp [List.map_const']
    · simp [hallow]

theorem orientation_bit_count (k : ℕ) :
    Fintype.card (Fin k → Bool) = 2^k := by
  simp

theorem transform_adjoint (U : Finset X) (sign : ℕ → ℤ) (f g : Finset X → ℤ) :
    (∑ S ∈ U.powerset, g S *
      ∑ A ∈ S.powerset, sign (S.card - A.card) * f A) =
    ∑ A ∈ U.powerset, f A *
      ∑ S ∈ U.powerset.filter (fun S => A ⊆ S),
        sign (S.card - A.card) * g S := by
  have hfilter {S : Finset X} (hS : S ∈ U.powerset) :
      U.powerset.filter (fun A => A ⊆ S) = S.powerset := by
    ext A
    simp only [mem_filter, mem_powerset] at *
    exact ⟨And.right, fun h => ⟨h.trans hS, h⟩⟩
  calc
    _ = ∑ S ∈ U.powerset, ∑ A ∈ U.powerset,
        if A ⊆ S then g S * (sign (S.card - A.card) * f A) else 0 := by
      apply sum_congr rfl
      intro S hS
      rw [← sum_filter, hfilter hS, mul_sum]
    _ = ∑ A ∈ U.powerset, ∑ S ∈ U.powerset,
        if A ⊆ S then g S * (sign (S.card - A.card) * f A) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro A _
      rw [← sum_filter, mul_sum]
      apply sum_congr rfl
      intro S _
      ring

private theorem cluster_occurrence (allow : Finset X → Bool)
    (t : Hierarchy X) (S : Finset X) (ht : t.valid allow) :
    t.occurs S ≤ 1 ∧ (t.occurs S ≠ 0 → S.Nonempty ∧ S ⊆ t.labels) := by
  induction t with
  | leaf x => simp [Hierarchy.occurs]
  | join left right ihl ihr =>
    obtain ⟨hd, _, hl, hr⟩ := ht
    obtain ⟨hL, hcL⟩ := ihl hl
    obtain ⟨hR, hcR⟩ := ihr hr
    by_cases hroot : left.labels ∪ right.labels = S
    · have h0L : left.occurs S = 0 := by
        by_contra h
        obtain ⟨x, hx⟩ := labels_nonempty right
        have hxS : x ∈ S := hroot ▸ mem_union_right _ hx
        exact disjoint_left.mp hd ((hcL h).2 hxS) hx
      have h0R : right.occurs S = 0 := by
        by_contra h
        obtain ⟨x, hx⟩ := labels_nonempty left
        have hxS : x ∈ S := hroot ▸ mem_union_left _ hx
        exact (disjoint_left.mp hd hx) ((hcR h).2 hxS)
      have hS : S.Nonempty := by
        rw [← hroot]
        exact (labels_nonempty left).mono subset_union_left
      simp [Hierarchy.occurs, Hierarchy.labels, hroot, h0L, h0R, hS]
    · have hNoBoth : left.occurs S = 0 ∨ right.occurs S = 0 := by
        by_cases h : left.occurs S = 0
        · exact Or.inl h
        · right
          by_contra h'
          obtain ⟨x, hx⟩ := (hcL h).1
          exact disjoint_left.mp hd ((hcL h).2 hx) ((hcR h').2 hx)
      simp only [Hierarchy.occurs, Hierarchy.labels, ite_eq_right hroot, zero_add]
      rcases hNoBoth with h | h
      · simp only [h, zero_add]
        exact ⟨hR, fun hz => ⟨(hcR hz).1, (hcR hz).2.trans subset_union_right⟩⟩
      · simp only [h, add_zero]
        exact ⟨hL, fun hz => ⟨(hcL hz).1, (hcL hz).2.trans subset_union_left⟩⟩

theorem cluster_occurs_at_most_once (allow : Finset X → Bool)
    (t : Hierarchy X) (S : Finset X) (ht : t.valid allow) :
    t.occurs S ≤ 1 := by
  exact (cluster_occurrence allow t S ht).1

theorem coefficient_counts_hierarchies (allow : Finset X → Bool) (S A : Finset X) :
    ((enumerate allow S.card S).map (fun t => t.occurs A)).sum =
      ((enumerate allow S.card S).filter (fun t => t.occurs A != 0)).length := by
  have aux (l : List (Hierarchy X)) (h : ∀ t ∈ l, t.occurs A ≤ 1) :
      (l.map (fun t => t.occurs A)).sum =
      (l.filter (fun t => t.occurs A != 0)).length := by
    induction l with
    | nil => rfl
    | cons t ts ih =>
      have hhead := h t (by simp)
      have htail := ih (fun u hu => h u (by simp [hu]))
      by_cases hzero : t.occurs A = 0
      · simp [hzero, htail]
      · have hone : t.occurs A = 1 := by omega
        simp [hone, htail, Nat.add_comm]
  exact aux _ (fun t ht => cluster_occurs_at_most_once allow t A
    ((enumerate_valid allow S t).mp ht).2)

omit [DecidableEq X] in
theorem forced_splits_in_all_displayers {B T : Type*}
    (binaryDisplays : B → Prop) (displays : T → Prop)
    (refines : B → T → Prop) (splitsB : B → Finset (Finset X))
    (splitsT : T → Finset (Finset X))
    (hcomplete : ∀ t, displays t → ∀ S,
      (∀ b, refines b t → S ∈ splitsB b) → S ∈ splitsT t)
    (hdisplay : ∀ b t, displays t → refines b t → binaryDisplays b)
    (S : Finset X) (hforced : ∀ b, binaryDisplays b → S ∈ splitsB b)
    (t : T) (ht : displays t) :
    S ∈ splitsT t := by
  exact hcomplete t ht S (fun b h => hforced b (hdisplay b t ht h))

theorem count_preserved_by_bijection {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) :
    Fintype.card A = Fintype.card B ∧ (Fintype.card A = 1 ↔ Fintype.card B = 1) := by
  have h := Fintype.card_congr e
  exact ⟨h, by rw [h]⟩

end

end ColourCutCountsChallenge
