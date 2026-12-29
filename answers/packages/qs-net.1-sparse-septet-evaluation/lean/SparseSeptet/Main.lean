module

public import SparseSeptet.Defs
public import SparseSeptet.Full

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SparseSeptet

private theorem mem_allSextets {k : CoordKey} :
    k ∈ allSextets ↔ ∃ a b : Finset (Fin 7),
      a.card = 3 ∧ b.card = 3 ∧ Disjoint a b ∧ {a,b} = k := by
  simp [allSextets, Finset.mem_biUnion, and_assoc]

theorem all_sextet_supports_six :
    ∀ k ∈ allSextets, (keySupport k).card = 6 := by
  intro k hk
  obtain ⟨a, b, ha, hb, hd, rfl⟩ := mem_allSextets.mp hk
  simp [keySupport, Finset.card_union_of_disjoint hd, ha, hb]

private theorem mem_allSextets_of_groups {k : CoordKey} (hk : k.card = 2)
    (ht : ∀ t ∈ k, Finset.card t = 3) (hs : (keySupport k).card = 6) :
    k ∈ allSextets := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hk
  have ha := ht a (by simp)
  have hb := ht b (by simp)
  refine mem_allSextets.mpr ⟨a, b, ha, hb, ?_, rfl⟩
  apply Finset.card_union_eq_card_add_card.mp
  simpa [keySupport, ha, hb] using hs

private def orderedCycleKeys (lab : Fin 7 → Fin 7) : Fin 7 → CoordKey :=
  ![key (lab 0) (lab 1) (lab 2) (lab 3) (lab 4) (lab 5),
    key (lab 0) (lab 1) (lab 6) (lab 3) (lab 4) (lab 5),
    key (lab 0) (lab 1) (lab 6) (lab 2) (lab 3) (lab 4),
    key (lab 0) (lab 5) (lab 6) (lab 2) (lab 3) (lab 4),
    key (lab 0) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3),
    key (lab 4) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3),
    key (lab 4) (lab 5) (lab 6) (lab 0) (lab 1) (lab 2)]

private theorem rowLab_blocks (a : Fin 6) (b : Fin 24) :
    rowLab (a,b) = fun i => @Fin.addCases 3 4 (fun _ => Fin 7) (perm3 a) (perm4 b) i := by
  funext j
  fin_cases j <;> rfl

private theorem left_range (a : Fin 6) (j : Fin 3) : (perm3 a j).val < 3 := by
  revert a j
  decide

private theorem right_range (b : Fin 24) (j : Fin 4) : 3 ≤ (perm4 b j).val := by
  revert b j
  decide

private theorem rowLab_injective (a : Fin 6) (b : Fin 24) :
    Function.Injective (rowLab (a,b)) := by
  have left : ∀ a : Fin 6, Function.Injective (perm3 a) := by
    change ∀ (a : Fin 6) (i j : Fin 3), perm3 a i = perm3 a j → i = j
    decide
  have right : ∀ b : Fin 24, Function.Injective (perm4 b) := by
    change ∀ (b : Fin 24) (i j : Fin 4), perm4 b i = perm4 b j → i = j
    decide
  have apart (i : Fin 3) (j : Fin 4) : perm3 a i ≠ perm4 b j := by
    intro heq
    have hval := congrArg Fin.val heq
    have hleft := left_range a i
    have hright := right_range b j
    omega
  rw [rowLab_blocks]
  intro x
  refine Fin.addCases (m := 3) (n := 4) ?_ ?_ x
  · intro i y
    refine Fin.addCases (m := 3) (n := 4) ?_ ?_ y
    · simp only [Fin.addCases_left]
      intro j h
      exact congrArg _ (left a h)
    · simp only [Fin.addCases_left, Fin.addCases_right]
      intro j h
      exact False.elim (apart i j h)
  · intro i y
    refine Fin.addCases (m := 3) (n := 4) ?_ ?_ y
    · simp only [Fin.addCases_left, Fin.addCases_right]
      intro j h
      exact False.elim (apart j i h.symm)
    · simp only [Fin.addCases_right]
      intro j h
      exact congrArg _ (right b h)

private theorem mem_allSextets_map (lab : Fin 7 → Fin 7) (hinj : Function.Injective lab)
    {k : CoordKey} (hk : k ∈ allSextets) : mapKey lab k ∈ allSextets := by
  obtain ⟨a,b,ha,hb,hd,rfl⟩ := mem_allSextets.mp hk
  have hd' : Disjoint (a.image lab) (b.image lab) :=
    (Finset.disjoint_image hinj).mpr hd
  exact mem_allSextets.mpr ⟨a.image lab, b.image lab,
    (Finset.card_image_of_injective _ hinj).trans ha,
    (Finset.card_image_of_injective _ hinj).trans hb, hd', by simp [mapKey]⟩

private theorem coord_key_mem (j : Fin 7) : orderedCycleKeys id j ∈ allSextets := by
  apply mem_allSextets_of_groups <;> revert j <;> decide

theorem row_keys_valid :
    ∀ i : CycleIndex, ∀ k ∈ cycleKeys (rowLab i), k ∈ allSextets := by
  rintro ⟨a,b⟩ k hk
  let lab := rowLab (a,b)
  obtain ⟨j, rfl⟩ : ∃ j, orderedCycleKeys lab j = k := by
    change k ∈ cycleKeys lab at hk
    simpa [Fin.exists_fin_succ, orderedCycleKeys, cycleKeys, eq_comm] using hk
  have moved (j : Fin 7) : orderedCycleKeys lab j = mapKey lab (orderedCycleKeys id j) := by
    fin_cases j <;> simp [orderedCycleKeys, key, mapKey]
  rw [moved]
  exact mem_allSextets_map lab (rowLab_injective a b) (coord_key_mem j)

theorem star_keys_valid : ∀ i : Fin 4, starKey i ∈ allSextets := by
  intro i
  apply mem_allSextets_of_groups <;> revert i <;> decide

theorem map_key_support {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) = (keySupport k).image lab := by
  ext x
  simp only [keySupport, mapKey, Finset.mem_biUnion, Finset.mem_image, id_eq]
  aesop

theorem mapped_support_six {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (k : CoordKey) (hk : k ∈ allSextets) :
    (keySupport (mapKey lab k)).card = 6 := by
  rw [map_key_support, Finset.card_image_of_injective _ hinj]
  exact all_sextet_supports_six k hk

theorem mapped_support_subset {α : Type*} [DecidableEq α]
    (lab : Fin 7 → α) (k : CoordKey) :
    keySupport (mapKey lab k) ⊆ Finset.univ.image lab := by
  rw [map_key_support]
  exact Finset.image_subset_image (Finset.subset_univ _)

theorem cycle_zero (w : CoordKey → ℚ) (lab : Fin 7 → Fin 7)
    (h : ∀ k ∈ cycleKeys lab, w k = 0) : cycleValue w lab = 0 := by
  have h1 := h (key (lab 0) (lab 1) (lab 2) (lab 3) (lab 4) (lab 5))
    (by simp [cycleKeys])
  have h2 := h (key (lab 0) (lab 1) (lab 6) (lab 3) (lab 4) (lab 5))
    (by simp [cycleKeys])
  have h3 := h (key (lab 0) (lab 1) (lab 6) (lab 2) (lab 3) (lab 4))
    (by simp [cycleKeys])
  have h4 := h (key (lab 0) (lab 5) (lab 6) (lab 2) (lab 3) (lab 4))
    (by simp [cycleKeys])
  have h5 := h (key (lab 0) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3))
    (by simp [cycleKeys])
  have h6 := h (key (lab 4) (lab 5) (lab 6) (lab 1) (lab 2) (lab 3))
    (by simp [cycleKeys])
  have h7 := h (key (lab 4) (lab 5) (lab 6) (lab 0) (lab 1) (lab 2))
    (by simp [cycleKeys])
  simp only [cycleValue, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- Lemma 1: an inactive seven-support has zero local output. -/
theorem zero_table (w : CoordKey → ℚ)
    (h : ∀ k ∈ allSextets, w k = 0) : septetTwice w = 0 := by
  have hv : ∀ i : CycleIndex, cycleValue w (rowLab i) = 0 := by
    intro i
    apply cycle_zero
    intro k hk
    exact h k (row_keys_valid i k hk)
  have hm : rawMinimum w = 0 := by
    unfold rawMinimum
    apply Finset.inf'_eq_of_forall
    intro i hi
    exact hv i
  simp [septetTwice, hm]

/-- Lemma 2: the actual one-taxon-extension candidate set. -/
theorem candidate_iff {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (Q : Finset α) (hQU : Q ⊆ U) (hQ : Q.card = 7) :
    Q ∈ candidateSupports U S ↔ ∃ T ∈ S, T ⊆ Q := by
  constructor
  · intro h
    obtain ⟨T,hT,himage⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,hx,hxQ⟩ := Finset.mem_image.mp himage
    refine ⟨T,hT,?_⟩
    rw [← hxQ]
    exact Finset.subset_insert _ _
  · rintro ⟨T,hT,hTQ⟩
    have hT6 := (hS T hT).2
    obtain ⟨x,hxT,hxQ⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hTQ, by omega⟩
    have hxU : x ∈ U := hQU (by rw [← hxQ]; simp)
    apply Finset.mem_biUnion.mpr
    refine ⟨T,hT,?_⟩
    exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxU,hxT⟩, hxQ⟩

/-- Theorem 3: skipping every noncandidate support loses no positive septet. -/
theorem sparse_omission_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S)
    (w : Key α → ℚ) (hw : supportedBy S w)
    (lab : Fin 7 → α) (hinj : Function.Injective lab)
    (hlab : ∀ i, lab i ∈ U)
    (hmiss : Finset.univ.image lab ∉ candidateSupports U S) :
    septetTwice (fun k => w (mapKey lab k)) = 0 := by
  apply zero_table
  intro k hk
  apply hw
  intro hkin
  have hQ : (Finset.univ.image lab).card = 7 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hQU : Finset.univ.image lab ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hlab i
  apply hmiss
  apply (candidate_iff U S hS _ hQU hQ).mpr
  exact ⟨keySupport (mapKey lab k), hkin, mapped_support_subset lab k⟩

/-- Theorem 3, ownership assertion: every candidate has a unique owner.
    `rank` is any injective numerical rank of the finite support-key order. -/
theorem unique_owner {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (rank : Finset α → ℕ)
    (hrank : Set.InjOn rank (S : Set (Finset α))) (Q : Finset α)
    (h : ∃ T ∈ S, T ⊆ Q) : ∃! T, owns S rank T Q := by
  let A := S.filter (fun T => T ⊆ Q)
  have hA : A.Nonempty := by
    obtain ⟨T,hT,hTQ⟩ := h
    exact ⟨T, Finset.mem_filter.mpr ⟨hT,hTQ⟩⟩
  let R := A.image rank
  have hR : R.Nonempty := hA.image rank
  obtain ⟨T,hT,hTr⟩ := Finset.mem_image.mp (Finset.min'_mem R hR)
  have hTS : T ∈ S := (Finset.mem_filter.mp hT).1
  have hTQ : T ⊆ Q := (Finset.mem_filter.mp hT).2
  have hmin : ∀ B ∈ S, B ⊆ Q → rank T ≤ rank B := by
    intro B hB hBQ
    rw [hTr]
    exact Finset.min'_le R _ (Finset.mem_image.mpr
      ⟨B, Finset.mem_filter.mpr ⟨hB,hBQ⟩, rfl⟩)
  refine ⟨T, ⟨hTS,hTQ,hmin⟩, ?_⟩
  intro B hB
  exact hrank hB.1 hTS (le_antisymm (hB.2.2 T hTS hTQ)
    (hmin B hB.1 hB.2.1))

/-- Theorem 3, uniqueness assertion: the extension taxon is unique for an owner. -/
theorem unique_extension {α : Type*} [DecidableEq α]
    (T Q : Finset α) (hT : T.card = 6) (hQ : Q.card = 7) (hTQ : T ⊆ Q) :
    ∃! x, x ∉ T ∧ insert x T = Q := by
  obtain ⟨x,hx,hxQ⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hTQ, by omega⟩
  refine ⟨x,⟨hx,hxQ⟩,?_⟩
  rintro y ⟨hy,hyQ⟩
  have hymem : y ∈ insert x T := by rw [hxQ, ← hyQ]; simp
  exact (Finset.mem_insert.mp hymem).resolve_right hy

/-- Theorem 3, operation count: exact number of candidate-generation visits. -/
theorem candidate_visits_exact {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    candidateVisits U S = S.card * (U.card - 6) := by
  unfold candidateVisits
  calc
    S.sum (fun T => (U \ T).card) = S.sum (fun _ => U.card - 6) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_sdiff_of_subset (hS T hT).1, (hS T hT).2]
    _ = S.card * (U.card - 6) := by simp

/-- Theorem 3, operation bound: distinct processed supports and finite budget. -/
theorem candidate_count_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    (candidateSupports U S).card ≤ S.card * (U.card - 6) := by
  calc
    (candidateSupports U S).card ≤
        S.sum (fun T => ((U \ T).image (fun x => insert x T)).card) :=
      Finset.card_biUnion_le
    _ ≤ candidateVisits U S := by
      apply Finset.sum_le_sum
      intro T hT
      exact Finset.card_image_le
    _ = S.card * (U.card - 6) := candidate_visits_exact U S hS

theorem evaluation_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    35280 * (candidateSupports U S).card ≤ 35280 * (S.card * (U.card - 6)) :=
  Nat.mul_le_mul_left _ (candidate_count_bound U S hS)

theorem total_probe_budget {α : Type*} [DecidableEq α]
    (U : Finset α) (S : Finset (Finset α)) (hS : validSupports U S) :
    7 * candidateVisits U S + 35280 * (candidateSupports U S).card ≤
      35287 * (S.card * (U.card - 6)) := by
  rw [candidate_visits_exact U S hS]
  have h := candidate_count_bound U S hS
  omega

/-- Proposition 4: dense data can make every septet positive. -/
theorem constant_table (c : ℚ) (hc : 0 ≤ c) : septetTwice (fun _ => c) = c := by
  have hv : ∀ i : CycleIndex, cycleValue (fun _ => c) (rowLab i) = c := by
    intro i
    simp [cycleValue]
  have hm : rawMinimum (fun _ => c) = c := by
    unfold rawMinimum
    apply Finset.inf'_eq_of_forall
    intro i hi
    exact hv i
  simp [septetTwice, hm, max_eq_right hc]

theorem septets_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 3).card = 35 := by
  rw [Finset.card_powersetCard, hQ]
  decide

theorem owner_probes_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 6).card = 7 := by
  rw [Finset.card_powersetCard, hQ]
  decide

theorem dense_output_count {α : Type*} [DecidableEq α] (U : Finset α) :
    (U.powersetCard 7).card * (Nat.choose 7 3) = 35 * U.card.choose 7 := by
  rw [Finset.card_powersetCard, show Nat.choose 7 3 = 35 by decide, Nat.mul_comm]

private theorem mixed_triple_not_star {k : CoordKey} (j : Fin 4)
    {group : Finset (Fin 7)} (hg : group ∈ k) {x y : Fin 7}
    (hx : x ∈ group) (hy : y ∈ group) (hxlow : x.val < 3) (hyhigh : 3 ≤ y.val) :
    k ≠ starKey j := by
  intro heq
  rw [heq] at hg
  simp only [starKey, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    have hylow : y.val < 3 := by rcases hy with rfl | rfl | rfl <;> decide
    omega
  · have hx := (Finset.mem_erase.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hxhigh : 3 ≤ x.val := by rcases hx with rfl | rfl | rfl | rfl <;> decide
    omega

private theorem star_cycle_positions (a : Fin 6) (b : Fin 24) :
    let keys := orderedCycleKeys (rowLab (a,b))
    keys 0 = starKey (bIndex (perm4 b 3)) ∧
    keys 6 = starKey (bIndex (perm4 b 0)) ∧
    ∀ r : Fin 7, r ≠ 0 → r ≠ 6 → ∀ j : Fin 4, keys r ≠ starKey j := by
  have low : ∀ a : Fin 6, ({perm3 a 0, perm3 a 1, perm3 a 2} : Finset (Fin 7)) = {0,1,2} := by
    decide
  have right₃ (b : Fin 24) :
      ({perm4 b 0, perm4 b 1, perm4 b 2} : Finset (Fin 7)) =
        ({3,4,5,6} : Finset (Fin 7)).erase ⟨(bIndex (perm4 b 3)).val + 3, by omega⟩ := by
    fin_cases b <;> decide
  have right₀ (b : Fin 24) :
      ({perm4 b 1, perm4 b 2, perm4 b 3} : Finset (Fin 7)) =
        ({3,4,5,6} : Finset (Fin 7)).erase ⟨(bIndex (perm4 b 0)).val + 3, by omega⟩ := by
    fin_cases b <;> decide
  refine ⟨?_, ?_, ?_⟩
  · change {{perm3 a 0, perm3 a 1, perm3 a 2}, {perm4 b 0, perm4 b 1, perm4 b 2}} = _
    rw [low, right₃]
    rfl
  · change {{perm4 b 1, perm4 b 2, perm4 b 3}, {perm3 a 0, perm3 a 1, perm3 a 2}} = _
    rw [Finset.pair_comm, low, right₀]
    rfl
  · intro r hr0 hr6 j
    fin_cases r
    · exact False.elim (hr0 rfl)
    · exact mixed_triple_not_star j (group := {perm3 a 0, perm3 a 1, perm4 b 3})
        (by change _ ∈ key _ _ _ _ _ _; simp [key, rowLab])
        (by simp) (by simp) (left_range a 0) (right_range b 3)
    · exact mixed_triple_not_star j (group := {perm3 a 0, perm3 a 1, perm4 b 3})
        (by change _ ∈ key _ _ _ _ _ _; simp [key, rowLab])
        (by simp) (by simp) (left_range a 0) (right_range b 3)
    · exact mixed_triple_not_star j (group := {perm3 a 0, perm4 b 2, perm4 b 3})
        (by change _ ∈ key _ _ _ _ _ _; simp [key, rowLab])
        (by simp) (by simp) (left_range a 0) (right_range b 3)
    · exact mixed_triple_not_star j (group := {perm3 a 0, perm4 b 2, perm4 b 3})
        (by change _ ∈ key _ _ _ _ _ _; simp [key, rowLab])
        (by simp) (by simp) (left_range a 0) (right_range b 3)
    · exact mixed_triple_not_star j (group := {perm3 a 1, perm3 a 2, perm4 b 0})
        (by change _ ∈ key _ _ _ _ _ _; simp [key, rowLab])
        (by simp) (by simp) (left_range a 1) (right_range b 0)
    · exact False.elim (hr6 rfl)

private theorem star_keys_injective : Function.Injective starKey := by
  change ∀ a b : Fin 4, starKey a = starKey b → a = b
  decide

private theorem on_star (q : Fin 4 → ℚ) (j : Fin 4) : starWeight q (starKey j) = q j := by
  simp [starWeight, star_keys_injective.eq_iff]

private theorem off_star (q : Fin 4 → ℚ) (k : CoordKey) (h : ∀ j, k ≠ starKey j) :
    starWeight q k = 0 := by
  simp [starWeight, h]

/-- Proposition 5, coefficient identity: middle terms vanish on the star. -/
theorem cycle_star (q : Fin 4 → ℚ) (i : CycleIndex) :
    cycleValue (starWeight q) (rowLab i) =
      q (bIndex (perm4 i.2 0)) + q (bIndex (perm4 i.2 3)) := by
  obtain ⟨a,b⟩ := i
  let keys := orderedCycleKeys (rowLab (a,b))
  obtain ⟨h0, h6, hmid⟩ := star_cycle_positions a b
  have zero (r : Fin 7) (hr0 : r ≠ 0) (hr6 : r ≠ 6) : starWeight q (keys r) = 0 :=
    off_star q _ (hmid r hr0 hr6)
  change starWeight q (keys 0) - starWeight q (keys 1) + starWeight q (keys 2) -
    starWeight q (keys 3) + starWeight q (keys 4) - starWeight q (keys 5) +
    starWeight q (keys 6) = _
  change keys 0 = _ at h0
  change keys 6 = _ at h6
  rw [h0, h6, zero 1 (by decide) (by decide), zero 2 (by decide) (by decide),
    zero 3 (by decide) (by decide), zero 4 (by decide) (by decide), zero 5 (by decide) (by decide),
    on_star, on_star]
  simp [add_comm]

private theorem pair_minimum_le (q : Fin 4 → ℚ) (a b : Fin 4) (hab : a ≠ b) :
    pairMinimum q ≤ q a + q b := by
  fin_cases a <;> fin_cases b <;>
    simp_all [pairMinimum, min_le_iff] <;> ring_nf <;> simp

private theorem raw_star (q : Fin 4 → ℚ) : rawMinimum (starWeight q) = pairMinimum q := by
  apply le_antisymm
  · have h : ∀ i : CycleIndex,
        rawMinimum (starWeight q) ≤ cycleValue (starWeight q) (rowLab i) := by
      intro i
      exact Finset.inf'_le _ (Finset.mem_univ i)
    have h01 := h (0,3)
    have h02 := h (0,1)
    have h03 := h (0,0)
    have h12 := h (0,7)
    have h13 := h (0,6)
    have h23 := h (0,12)
    rw [cycle_star] at h01 h02 h03 h12 h13 h23
    norm_num [perm4, bIndex] at h01 h02 h03 h12 h13 h23
    exact le_min h01 (le_min h02 (le_min h03 (le_min h12 (le_min h13 h23))))
  · apply Finset.le_inf'
    intro i hi
    rw [cycle_star]
    apply pair_minimum_le
    have distinct : ∀ b : Fin 24, bIndex (perm4 b 0) ≠ bIndex (perm4 b 3) := by decide
    exact distinct i.2

/-- Proposition 5: complete arbitrary-weight star family, including the clip. -/
theorem star_formula (q : Fin 4 → ℚ) :
    septetTwice (starWeight q) = max 0 (pairMinimum q) := by
  rw [septetTwice, raw_star]

theorem star_positive_iff (q : Fin 4 → ℚ) (hq : ∀ i, 0 ≤ q i) :
    0 < septetTwice (starWeight q) ↔
      ∀ i j : Fin 4, i ≠ j → q i ≠ 0 ∨ q j ≠ 0 := by
  have hp : 0 < pairMinimum q ↔
      ∀ i j : Fin 4, i ≠ j → 0 < q i + q j := by
    constructor
    · intro h i j hij
      exact lt_of_lt_of_le h (pair_minimum_le q i j hij)
    · intro h
      exact lt_min (h 0 1 (by decide)) (lt_min (h 0 2 (by decide))
        (lt_min (h 0 3 (by decide)) (lt_min (h 1 2 (by decide))
          (lt_min (h 1 3 (by decide)) (h 2 3 (by decide))))))
  rw [star_formula]
  have hmax : (0 : ℚ) < max 0 (pairMinimum q) ↔ 0 < pairMinimum q := by
    simp only [lt_max_iff, lt_self_iff_false, false_or]
  rw [hmax, hp]
  constructor
  · intro h i j hij
    by_contra! hz
    have hh := h i j hij
    simp [hz.1, hz.2] at hh
  · intro h i j hij
    rcases h i j hij with hi | hj
    · have hpos : 0 < q i := (lt_or_eq_of_le (hq i)).resolve_right (Ne.symm hi)
      linarith [hq j]
    · have hpos : 0 < q j := (lt_or_eq_of_le (hq j)).resolve_right (Ne.symm hj)
      linarith [hq i]

private def firstTriple : Finset (Fin 7) := {0,1,2}

private def secondTriple (j : Fin 3) : Finset (Fin 7) :=
  ({3,4,5,6} : Finset (Fin 7)).erase ⟨j.val + 3, by omega⟩

private theorem column_zero (j : Fin 3) :
    (Finset.univ.filter (fun x => dnaColumn j x = 0)) = firstTriple := by
  fin_cases j <;> decide

private theorem column_one (j : Fin 3) :
    (Finset.univ.filter (fun x => dnaColumn j x = 1)) = secondTriple j := by
  fin_cases j <;> decide

private theorem column_two (j : Fin 3) :
    (Finset.univ.filter (fun x => dnaColumn j x = 2)).card = 1 := by
  fin_cases j <;> decide

private theorem homogeneous_triple (j : Fin 3) (a : Finset (Fin 7)) (ha : a.card = 3)
    (hom : ∀ x ∈ a, ∀ y ∈ a, dnaColumn j x = dnaColumn j y) :
    a = firstTriple ∨ a = secondTriple j := by
  obtain ⟨x,hx⟩ : a.Nonempty := Finset.card_pos.mp (by omega)
  have subset : a ⊆ Finset.univ.filter (fun y => dnaColumn j y = dnaColumn j x) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hom y hy x hx⟩
  generalize hcolor : dnaColumn j x = color at subset
  fin_cases color
  · change a ⊆ Finset.univ.filter (fun y => dnaColumn j y = 0) at subset
    rw [column_zero] at subset
    exact Or.inl (Finset.eq_of_subset_of_card_le subset (by rw [ha]; decide))
  · change a ⊆ Finset.univ.filter (fun y => dnaColumn j y = 1) at subset
    rw [column_one] at subset
    have hc : ∀ j : Fin 3, (secondTriple j).card = 3 := by decide
    exact Or.inr (Finset.eq_of_subset_of_card_le subset (by rw [ha, hc]))
  · change a ⊆ Finset.univ.filter (fun y => dnaColumn j y = 2) at subset
    have hc := Finset.card_le_card subset
    rw [column_two, ha] at hc
    omega

private theorem column_key (j : Fin 3) {k : CoordKey} (hk : k ∈ allSextets) :
    supportsColumn (dnaColumn j) k ↔ k = starKey (Fin.castLE (by decide : 3 ≤ 4) j) := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,hd,rfl⟩ := mem_allSextets.mp hk
    have hA := homogeneous_triple j a ha (h.1 a (by simp))
    have hB := homogeneous_triple j b hb (h.1 b (by simp))
    have hne : a ≠ b := by
      intro heq
      obtain ⟨x, hx⟩ : a.Nonempty := Finset.card_pos.mp (by omega)
      exact (Finset.disjoint_left.mp hd) hx (heq ▸ hx)
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact False.elim (hne (hA.trans hB.symm))
    · rw [hA,hB]
      rfl
    · rw [hA,hB, Finset.pair_comm]
      rfl
    · exact False.elim (hne (hA.trans hB.symm))
  · intro h
    rw [h]
    have valid : ∀ j : Fin 3,
        supportsColumn (dnaColumn j) (starKey (Fin.castLE (by decide : 3 ≤ 4) j)) := by decide
    exact valid j

/-- Proposition 6, source bridge: literal DNA columns give the stated counts. -/
theorem dna_star_bridge : ∀ k, dnaWeight k = starWeight exampleQ k := by
  intro k
  by_cases hk : k ∈ allSextets
  · unfold dnaWeight
    rw [ite_eq_left hk]
    simp_rw [column_key _ hk]
    simp only [starWeight, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (if k = starKey 0 then (1 : ℚ) else 0) +
      ((if k = starKey 1 then 1 else 0) + (if k = starKey 2 then 1 else 0)) =
      (if k = starKey 0 then 1 else 0) + ((if k = starKey 1 then 1 else 0) +
      ((if k = starKey 2 then 1 else 0) + (if k = starKey 3 then 0 else 0)))
    simp
  · have hne : ∀ i : Fin 4, k ≠ starKey i := by
      intro i hi
      exact hk (hi.symm ▸ star_keys_valid i)
    simp [dnaWeight, hk, starWeight, hne]

/-- Proposition 6: the normalized 3|4 weight is 1/6 on the three-column MSA. -/
theorem dna_counterexample : septetTwice dnaWeight / 6 = 1 / 6 := by
  have hf : dnaWeight = starWeight exampleQ := funext dna_star_bridge
  rw [hf, star_formula]
  norm_num [pairMinimum, exampleQ]

/-- Proposition 6, second assertion: initial six-taxon sextets vanish. -/
theorem dna_zero_initial_sextets :
    ∀ k ∈ allSextets, (6 : Fin 7) ∉ keySupport k → dnaWeight k = 0 := by
  have active_uses_last : ∀ i : Fin 4, exampleQ i ≠ 0 → (6 : Fin 7) ∈ keySupport (starKey i) := by
    decide
  intro k _ hk
  rw [dna_star_bridge]
  apply Finset.sum_eq_zero
  intro i _
  split
  · rename_i heq
    by_contra h
    exact hk (heq.symm ▸ active_uses_last i h)
  · rfl

end SparseSeptet
