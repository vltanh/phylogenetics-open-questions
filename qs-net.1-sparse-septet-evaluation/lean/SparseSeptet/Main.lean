import SparseSeptet.Defs
import SparseSeptet.Full

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SparseSeptet

/- Finite checks concern only the 70 sextets and 144 label orders on seven
   positions. They are ordinary `decide` proofs, not native_decide or axioms. -/
theorem all_sextet_supports_six :
    ∀ k ∈ allSextets, (keySupport k).card = 6 := by decide

theorem row_keys_valid :
    ∀ i : CycleIndex, ∀ k ∈ cycleKeys (rowLab i), k ∈ allSextets := by decide

theorem star_keys_valid : ∀ i : Fin 4, starKey i ∈ allSextets := by decide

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
  norm_num [Finset.card_powersetCard, hQ]

theorem owner_probes_per_support {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 7) : (Q.powersetCard 6).card = 7 := by
  norm_num [Finset.card_powersetCard, hQ]

theorem dense_output_count {α : Type*} [DecidableEq α] (U : Finset α) :
    (U.powersetCard 7).card * (Nat.choose 7 3) = 35 * U.card.choose 7 := by
  norm_num [Finset.card_powersetCard, Nat.mul_comm]

/-- Proposition 5, coefficient identity: middle terms vanish on the star. -/
theorem cycle_star (q : Fin 4 → ℚ) (i : CycleIndex) :
    cycleValue (starWeight q) (rowLab i) =
      q (bIndex (perm4 i.2 0)) + q (bIndex (perm4 i.2 3)) := by
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [cycleValue, starWeight, starKey, key, rowLab, perm3, perm4, bIndex,
      Fin.sum_univ_succ] <;> ring

private theorem pair_minimum_le (q : Fin 4 → ℚ) (a b : Fin 4) (hab : a ≠ b) :
    pairMinimum q ≤ q a + q b := by
  fin_cases a <;> fin_cases b <;>
    simp_all [pairMinimum, min_le_iff, add_comm]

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
    rcases i with ⟨a,b⟩
    fin_cases b <;> decide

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
    simpa [hz.1, hz.2] using hh
  · intro h i j hij
    rcases h i j hij with hi | hj
    · have hpos : 0 < q i := (lt_or_eq_of_le (hq i)).resolve_right (Ne.symm hi)
      linarith [hq j]
    · have hpos : 0 < q j := (lt_or_eq_of_le (hq j)).resolve_right (Ne.symm hj)
      linarith [hq i]

/-- Proposition 6, source bridge: literal DNA columns give the stated counts. -/
theorem dna_star_bridge : ∀ k, dnaWeight k = starWeight exampleQ k := by
  have finite_check : ∀ k ∈ allSextets, dnaWeight k = starWeight exampleQ k := by
    decide
  intro k
  by_cases hk : k ∈ allSextets
  · exact finite_check k hk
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
  decide

end SparseSeptet
