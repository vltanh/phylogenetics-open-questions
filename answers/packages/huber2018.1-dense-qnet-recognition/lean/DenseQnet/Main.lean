import DenseQnet.Defs

set_option autoImplicit false
open scoped BigOperators

namespace DenseQnet

variable {α : Type*} [DecidableEq α]

theorem minimalPair_exists {U : Finset α} {H : Finset (Finset α)}
    (h : Hierarchy U H) {a b : α} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ C, MinimalPair H C a b := by
  classical
  let S := H.filter (fun C => a ∈ C ∧ b ∈ C)
  have hs : S.Nonempty := ⟨U, by simp [S, h.root, ha, hb]⟩
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image S Finset.card hs
  have hc : C ∈ H ∧ a ∈ C ∧ b ∈ C := by simpa [S] using hC
  refine ⟨C, hc.1, hc.2.1, hc.2.2, ?_⟩
  intro D hD haD hbD
  rcases h.laminar C hc.1 D hD with hCD | hDC | hdis
  · exact hCD
  · have heq : D = C := Finset.eq_of_subset_of_card_le hDC
        (hmin D (by simp [S, hD, haD, hbD]))
    exact heq.symm.subset
  · exact False.elim ((Finset.disjoint_left.mp hdis) hc.2.1 haD)

theorem pairCluster_eq_minimal {U C : Finset α} {H : Finset (Finset α)}
    (h : Hierarchy U H) {a b : α} (hc : MinimalPair H C a b) :
    pairCluster U H a b = C := by
  classical
  ext c
  constructor
  · intro hmem
    have hn := (Finset.mem_filter.mp hmem).2
    by_contra hnC
    exact hn ⟨C, hc.1, hc.2.1, hc.2.2.1, hnC⟩
  · intro hcC
    apply Finset.mem_filter.mpr
    refine ⟨h.subset C hc.1 hcC, ?_⟩
    rintro ⟨D, hD, haD, hbD, hnot⟩
    exact hnot (hc.2.2.2 D hD haD hbD hcC)

theorem pairCluster_mem {U : Finset α} {H : Finset (Finset α)}
    (h : Hierarchy U H) {a b : α} (ha : a ∈ U) (hb : b ∈ U) :
    pairCluster U H a b ∈ H := by
  obtain ⟨C, hc⟩ := minimalPair_exists h ha hb
  rw [pairCluster_eq_minimal h hc]
  exact hc.1

theorem every_nonsingleton_is_pair {U C : Finset α} {H : Finset (Finset α)}
    (h : Hierarchy U H) (hC : C ∈ H) (hsize : 2 ≤ C.card) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ MinimalPair H C a b := by
  classical
  obtain ⟨a, ha⟩ := h.nonempty C hC
  have haU := h.subset C hC ha
  let S := H.filter (fun D => D ⊂ C ∧ a ∈ D)
  have hsingle : ({a} : Finset α) ⊂ C := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by simpa using ha, ?_⟩
    intro heq
    have : C.card = 1 := by rw [← heq]; simp
    omega
  have hs : S.Nonempty := ⟨{a}, by simp [S, h.singleton a haU, hsingle]⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S Finset.card hs
  have haA : A ∈ H ∧ A ⊂ C ∧ a ∈ A := by simpa [S] using hA
  have hnot : ¬ C ⊆ A := fun hCA =>
    (Finset.ssubset_iff_subset_ne.mp haA.2.1).2
      (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp haA.2.1).1 hCA)
  obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp hnot
  have hab : a ≠ b := by intro heq; subst b; exact hbA haA.2.2
  refine ⟨a, ha, b, hb, hab, hC, ha, hb, ?_⟩
  intro D hD haD hbD
  rcases h.laminar C hC D hD with hCD | hDC | hdis
  · exact hCD
  · by_cases heq : D = C
    · exact heq.symm.subset
    have hdproper : D ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hDC, heq⟩
    have hdcard : D.card ≤ A.card := hmax D (by simp [S, hD, hdproper, haD])
    rcases h.laminar A haA.1 D hD with hAD | hDA | hdisAD
    · have hDAeq : A = D := Finset.eq_of_subset_of_card_le hAD hdcard
      exact False.elim (hbA (hDAeq.symm ▸ hbD))
    · exact False.elim (hbA (hDA hbD))
    · exact False.elim ((Finset.disjoint_left.mp hdisAD) haA.2.2 haD)
  · exact False.elim ((Finset.disjoint_left.mp hdis) ha haD)

theorem hierarchy_recovered {U : Finset α} {H : Finset (Finset α)}
    (h : Hierarchy U H) : recoveredFamily U H = H := by
  classical
  ext C
  constructor
  · intro hC
    rcases Finset.mem_union.mp hC with hs | hp
    · rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
      exact h.singleton a ha
    · rcases Finset.mem_biUnion.mp hp with ⟨a, ha, hpair⟩
      rcases Finset.mem_image.mp hpair with ⟨b, hb, hcluster⟩
      rw [← hcluster]
      exact pairCluster_mem h ha (Finset.mem_erase.mp hb).2
  · intro hC
    by_cases hsize : 2 ≤ C.card
    · obtain ⟨a, ha, b, hb, hab, hmin⟩ := every_nonsingleton_is_pair h hC hsize
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨a, h.subset C hC ha, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, h.subset C hC hb⟩,
        pairCluster_eq_minimal h hmin⟩
    · have hcpos : 0 < C.card := Finset.card_pos.mpr (h.nonempty C hC)
      have hc1 : C.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨a, h.subset {a} hC (by simp), rfl⟩

theorem endpoint_step_exact (left right x : ℕ) (h : left < right) :
    endpointStep left right x = (min left x, max right x) := by
  unfold endpointStep between
  split_ifs with h₁ h₂
  · have hx : x < left := by omega
    simp [Nat.min_eq_right (by omega : x ≤ left), Nat.max_eq_left (by omega : x ≤ right)]
  · have hx : right < x := by omega
    simp [Nat.min_eq_left (by omega : left ≤ x), Nat.max_eq_right (by omega : right ≤ x)]
  · have hx₁ : left ≤ x := by omega
    have hx₂ : x ≤ right := by omega
    simp [Nat.min_eq_left hx₁, Nat.max_eq_left hx₂]

theorem endpoint_step_bounds (left right x : ℕ) (h : left < right) :
    let p := endpointStep left right x
    p.1 < p.2 ∧ p.1 ≤ left ∧ right ≤ p.2 ∧ p.1 ≤ x ∧ x ≤ p.2 := by
  rw [endpoint_step_exact left right x h]
  dsimp
  constructor
  · exact lt_of_le_of_lt (Nat.min_le_left _ _) (lt_of_lt_of_le h (Nat.le_max_left _ _))
  exact ⟨Nat.min_le_left _ _, Nat.le_max_left _ _, Nat.min_le_right _ _, Nat.le_max_right _ _⟩

theorem endpoint_fold_bounds (xs : List ℕ) (left right : ℕ) (h : left < right) :
    let p := endpointFold left right xs
    p.1 < p.2 ∧ p.1 ≤ left ∧ right ≤ p.2 ∧ ∀ x ∈ xs, p.1 ≤ x ∧ x ≤ p.2 := by
  induction xs generalizing left right with
  | nil => simp [endpointFold, h]
  | cons x xs ih =>
      have hs := endpoint_step_bounds left right x h
      let q := endpointStep left right x
      have hq : q.1 < q.2 := hs.1
      have hi := ih q.1 q.2 hq
      change (endpointFold q.1 q.2 xs).1 < (endpointFold q.1 q.2 xs).2 ∧ _
      refine ⟨hi.1, hi.2.1.trans hs.2.1, hs.2.2.1.trans hi.2.2.1, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hi.2.1.trans hs.2.2.2.1, hs.2.2.2.2.trans hi.2.2.1⟩
      · exact hi.2.2.2 y hy

theorem ranks_recovered (U : Finset ℕ) (r a : ℕ) (hr : r ∈ U)
    (ha : a ∈ U) (hmin : ∀ b ∈ U, r ≤ b) :
    recoveredRank U r a = naturalRank U a := by
  classical
  by_cases heq : a = r
  · subst a
    have hf : U.filter (fun b => b < r) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hb
      exact Nat.not_lt.mpr (hmin b hb)
    simp [recoveredRank, naturalRank, hf]
  · have hra : r < a := lt_of_le_of_ne (hmin a ha) (Ne.symm heq)
    have hsplit : U.filter (fun b => b < a) = insert r (U.filter (fun b => between r b a)) := by
      ext b
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hb, hba⟩
        by_cases hbr : b = r
        · exact Or.inl hbr
        · right
          have := hmin b hb
          exact ⟨hb, Or.inl ⟨by omega, hba⟩⟩
      · rintro (rfl | ⟨hb, hbbetween⟩)
        · exact ⟨hr, hra⟩
        · exact ⟨hb, by rcases hbbetween with ⟨_, h₁⟩ | ⟨h₁, h₂⟩ <;> omega⟩
    have hn : r ∉ U.filter (fun b => between r b a) := by
      intro hrBetween
      rcases (Finset.mem_filter.mp hrBetween).2 with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact (Nat.lt_irrefl r) hl
      · exact (Nat.lt_irrefl r) hr
    simp [recoveredRank, heq, naturalRank, hsplit, hn, Nat.add_comm]

theorem naturalRank_strict (U : Finset ℕ) {a b : ℕ} (ha : a ∈ U) (hab : a < b) :
    naturalRank U a < naturalRank U b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    have hh := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hh.1, hh.2.trans hab⟩
  · intro heq
    have hmem : a ∈ U.filter (fun x => x < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← heq] at hmem
    exact (Nat.lt_irrefl a) (Finset.mem_filter.mp hmem).2

theorem local_codec_exact (q : Qnet) : decodeRecord (localRecord q) = q := by
  cases q <;> rfl

theorem qnet_type_count : Fintype.card Qnet = 15 := by decide

theorem quartet_median_patterns_distinct {p q : Fin 3}
    (h : splitMedians p = splitMedians q) : p = q := by
  fin_cases p <;> fin_cases q <;> try rfl
  all_goals
    exfalso
    have h₁ := congrFun h (1 : Fin 4)
    have h₂ := congrFun h (2 : Fin 4)
    have h₃ := congrFun h (3 : Fin 4)
    norm_num [splitMedians, leftPairContains] at *

theorem one_cell_trinet_obstruction (p q : Fin 3) (a b : Fin 4) :
    trinetCycle (.split p true true) a ≠ trinetCycle (.split q false false) b := by
  simp [trinetCycle]

theorem randomized_query_accounting {ι : Type*} (rows : Finset ι)
    (baseAccept error : ℝ) (mutantAccept queryProb : ι → ℝ)
    (hbase : 1 - error ≤ baseAccept)
    (hmutant : ∀ i ∈ rows, mutantAccept i ≤ error)
    (hcoupling : ∀ i ∈ rows, baseAccept - mutantAccept i ≤ queryProb i) :
    (rows.card : ℝ) * (1 - 2 * error) ≤ ∑ i ∈ rows, queryProb i := by
  calc
    (rows.card : ℝ) * (1 - 2 * error) = ∑ _i ∈ rows, (1 - 2 * error) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ rows, queryProb i := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := hmutant i hi
      have hc := hcoupling i hi
      linarith

theorem validates_exact {ι : Type*} (rows : Finset ι) (input candidate : ι → Qnet) :
    Validates rows input candidate ↔ ∀ q ∈ rows, input q = candidate q := Iff.rfl

theorem trace_indistinguishable {ι : Type*} (t : DecisionTree ι) (f g : ι → Bool)
    (h : ∀ i ∈ t.queries f, f i = g i) : t.eval f = t.eval g := by
  induction t with
  | accept => rfl
  | reject => rfl
  | ask i yes no ihyes ihno =>
      have hi : f i = g i := h i (by simp [DecisionTree.queries])
      cases hfi : f i
      · have hgi : g i = false := hi.symm.trans hfi
        simp only [DecisionTree.eval, hfi, hgi, Bool.false_eq_true, ↓reduceIte]
        apply ihno
        intro j hj
        exact h j (by simp [DecisionTree.queries, hfi, hj])
      · have hgi : g i = true := hi.symm.trans hfi
        simp only [DecisionTree.eval, hfi, hgi, ↓reduceIte]
        apply ihyes
        intro j hj
        exact h j (by simp [DecisionTree.queries, hfi, hj])

theorem every_coordinate_required {ι : Type*} [DecidableEq ι]
    (t : DecisionTree ι) (hzero : t.eval (fun _ => false) = true)
    (hone : ∀ i, t.eval (fun j => decide (j = i)) = false) :
    ∀ i, i ∈ t.queries (fun _ => false) := by
  intro i
  by_contra hmissing
  have heq := trace_indistinguishable t (fun _ => false) (fun j => decide (j = i)) (by
    intro j hj
    have hne : j ≠ i := by intro he; subst j; exact hmissing hj
    simp [hne])
  rw [hzero, hone i] at heq
  contradiction

end DenseQnet
