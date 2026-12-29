import TrivialAlignment.PartitionDefs

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

theorem iid_assignment_weights_sum {α κ : Type*} [Fintype α] [Fintype κ]
    (π : α → ℝ) (hsum : ∑ a, π a = 1) :
    (∑ state : κ → α, ∏ k, π (state k)) = 1 := by
  classical
  calc
    (∑ state : κ → α, ∏ k, π (state k)) = ∏ _k : κ, ∑ a, π a :=
      (Fintype.prod_sum (fun (_k : κ) (a : α) => π a)).symm
    _ = 1 := by simp [hsum]

theorem compatible_iff_components {n : ℕ} {α κ : Type*}
    (component : Fin (n + 1) → κ) (c : Column n α) (state : κ → α) :
    ColumnCompatible component c state ↔
      ∀ k, componentAllows component c k (state k) := by
  constructor
  · intro h k i hi
    simpa [hi] using h i
  · intro h i
    exact h (component i) i rfl

theorem compatible_observation {n : ℕ} {α κ : Type*}
    {component : Fin (n + 1) → κ} {c : Column n α} {state : κ → α}
    (h : ColumnCompatible component c state) {i : Fin (n + 1)} {a : α}
    (hi : c i = some a) : state (component i) = a := by
  rcases h i with hn | hs
  · rw [hi] at hn
    cases hn
  · exact (Option.some.inj (hi.symm.trans hs)).symm

theorem partitionMass_factorization {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c = ∏ k, componentFactor π component c k := by
  classical
  unfold partitionMass componentFactor
  calc
    (∑ state : κ → α,
        if ColumnCompatible component c state then ∏ k, π (state k) else 0) =
        ∑ state : κ → α,
          ∏ k, if componentAllows component c k (state k) then π (state k) else 0 := by
      apply Finset.sum_congr rfl
      intro state _
      by_cases h : ColumnCompatible component c state
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro k _
        exact (if_pos ((compatible_iff_components component c state).mp h k)).symm
      · rw [if_neg h]
        have hex : ∃ k, ¬componentAllows component c k (state k) := by
          by_contra! hall
          exact h ((compatible_iff_components component c state).mpr hall)
        obtain ⟨k, hk⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
    _ = ∏ k, ∑ a, if componentAllows component c k a then π a else 0 :=
      (Fintype.prod_sum (fun k a =>
        if componentAllows component c k a then π a else 0)).symm

theorem componentFactor_nonneg {n : ℕ} {α κ : Type*} [Fintype α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (component : Fin (n + 1) → κ) (c : Column n α) (k : κ) :
    0 ≤ componentFactor π component c k := by
  classical
  unfold componentFactor
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact hπ a
  · exact le_rfl

theorem componentFactor_le_one {n : ℕ} {α κ : Type*} [Fintype α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α) (k : κ) :
    componentFactor π component c k ≤ 1 := by
  classical
  rw [← hsum]
  unfold componentFactor
  apply Finset.sum_le_sum
  intro a _
  split_ifs
  · exact le_rfl
  · exact hπ a

theorem componentFactor_le_observed {n : ℕ} {α κ : Type*} [Fintype α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (component : Fin (n + 1) → κ) (c : Column n α)
    (i : Fin (n + 1)) (a : α) (hi : c i = some a) :
    componentFactor π component c (component i) ≤ π a := by
  classical
  have hzero : ∀ b, b ≠ a → ¬componentAllows component c (component i) b := by
    intro b hba hb
    rcases hb i rfl with hn | he
    · rw [hi] at hn
      cases hn
    · exact hba (Option.some.inj (he.symm.trans hi))
  unfold componentFactor
  rw [Finset.sum_eq_single a]
  · split_ifs
    · exact le_rfl
    · exact hπ a
  · intro b _ hba
    exact if_neg (hzero b hba)
  · simp

theorem componentFactor_eq_observed {n : ℕ} {α κ : Type*} [Fintype α]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α)
    (state : κ → α) (hc : ColumnCompatible component c state)
    (i : Fin (n + 1)) (a : α) (hi : c i = some a) :
    componentFactor π component c (component i) = π a := by
  classical
  have hs := compatible_observation hc hi
  have ha : componentAllows component c (component i) a := by
    simpa [hs] using (compatible_iff_components component c state).mp hc (component i)
  have hzero : ∀ b, b ≠ a → ¬componentAllows component c (component i) b := by
    intro b hba hb
    rcases hb i rfl with hn | he
    · rw [hi] at hn
      cases hn
    · exact hba (Option.some.inj (he.symm.trans hi))
  unfold componentFactor
  rw [Finset.sum_eq_single a]
  · exact if_pos ha
  · intro b _ hba
    exact if_neg (hzero b hba)
  · simp

theorem mem_observedComponents {n : ℕ} {α κ : Type*} [Fintype κ]
    (component : Fin (n + 1) → κ) (c : Column n α) (k : κ) :
    k ∈ observedComponents component c ↔ ∃ i a, component i = k ∧ c i = some a := by
  classical
  simp [observedComponents]

theorem componentFactor_eq_one_of_unobserved {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α)
    (k : κ) (hk : k ∉ observedComponents component c) :
    componentFactor π component c k = 1 := by
  classical
  have hnone : ∀ i, component i = k → c i = none := by
    intro i hi
    cases he : c i with
    | none => rfl
    | some a =>
        exfalso
        exact hk ((mem_observedComponents component c k).2 ⟨i, a, hi, he⟩)
  have ha : ∀ a, componentAllows component c k a := by
    intro a i hi
    exact Or.inl (hnone i hi)
  simpa [componentFactor, ha] using hsum

theorem partitionMass_compatible_formula {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α)
    (state : κ → α) (hc : ColumnCompatible component c state) :
    partitionMass π component c =
      ∏ k ∈ observedComponents component c, π (state k) := by
  classical
  rw [partitionMass_factorization]
  calc
    (∏ k, componentFactor π component c k) =
        ∏ k ∈ observedComponents component c, componentFactor π component c k :=
      (Finset.prod_subset (Finset.subset_univ _)
        (fun k _ hk => componentFactor_eq_one_of_unobserved π hsum component c k hk)).symm
    _ = ∏ k ∈ observedComponents component c, π (state k) := by
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨i, a, hik, hia⟩ := (mem_observedComponents component c k).1 hk
      have hs : state k = a := by
        simpa [hik] using compatible_observation hc hia
      rw [hs, ← hik]
      exact componentFactor_eq_observed π component c state hc i a hia

theorem columnBound_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (c : Column n α) :
    0 ≤ columnBound π c := by
  unfold columnBound
  exact Finset.prod_nonneg fun a _ => hπ a

theorem partitionMass_nonneg {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (component : Fin (n + 1) → κ) (c : Column n α) :
    0 ≤ partitionMass π component c := by
  rw [partitionMass_factorization]
  exact Finset.prod_nonneg fun k _ => componentFactor_nonneg π hπ component c k

theorem partitionMass_eq_zero_of_incompatible {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α)
    (h : ¬∃ state, ColumnCompatible component c state) :
    partitionMass π component c = 0 := by
  classical
  have hn : ∀ state, ¬ColumnCompatible component c state := by
    intro state hs
    exact h ⟨state, hs⟩
  simp [partitionMass, hn]

theorem partitionMass_le_columnBound {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c ≤ columnBound π c := by
  classical
  by_cases hex : ∃ state, ColumnCompatible component c state
  · obtain ⟨state, hc⟩ := hex
    let pick : α → Fin (n + 1) := fun a =>
      if ha : a ∈ columnSupport c then Classical.choose (Finset.mem_filter.mp ha).2 else 0
    have hpick : ∀ a ∈ columnSupport c, c (pick a) = some a := by
      intro a ha
      simp only [pick, dif_pos ha]
      exact Classical.choose_spec (Finset.mem_filter.mp ha).2
    let chosen : α → κ := fun a => component (pick a)
    have hchosen : ∀ a ∈ columnSupport c, state (chosen a) = a := by
      intro a ha
      exact compatible_observation hc (hpick a ha)
    have hinj : Set.InjOn chosen (columnSupport c) := by
      intro a ha b hb hab
      calc
        a = state (chosen a) := (hchosen a ha).symm
        _ = state (chosen b) := congrArg state hab
        _ = b := hchosen b hb
    rw [partitionMass_factorization]
    calc
      (∏ k, componentFactor π component c k) ≤
          ∏ k ∈ (columnSupport c).image chosen, componentFactor π component c k :=
        Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
          (fun k _ => componentFactor_nonneg π hπ component c k)
          (fun k _ _ => componentFactor_le_one π hπ hsum component c k)
      _ = ∏ a ∈ columnSupport c, componentFactor π component c (chosen a) :=
        Finset.prod_image hinj
      _ ≤ ∏ a ∈ columnSupport c, π a :=
        Finset.prod_le_prod₀
          (fun a _ => componentFactor_nonneg π hπ component c (chosen a))
          (fun a ha => componentFactor_le_observed π hπ component c (pick a) a (hpick a ha))
      _ = columnBound π c := rfl
  · rw [partitionMass_eq_zero_of_incompatible π component c hex]
    exact columnBound_nonneg π hπ c

theorem forestMixture_nonneg {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    0 ≤ forestMixture π weight component c := by
  unfold forestMixture
  exact Finset.sum_nonneg fun h _ =>
    mul_nonneg (hw h) (partitionMass_nonneg π hπ (component h) c)

theorem forestMixture_le_columnBound {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h) (hweight : ∑ h, weight h = 1)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    forestMixture π weight component c ≤ columnBound π c := by
  unfold forestMixture
  calc
    (∑ h, weight h * partitionMass π (component h) c) ≤
        ∑ h, weight h * columnBound π c :=
      Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
        (partitionMass_le_columnBound π hπ hsum (component h) c) (hw h)
    _ = (∑ h, weight h) * columnBound π c := (Finset.sum_mul _ _ _).symm
    _ = columnBound π c := by rw [hweight, one_mul]

theorem zeroMass_eq_partitionMass {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (c : Column n α) :
    zeroMass π c = partitionMass π (fun _ : Fin (n + 1) => ()) c := by
  rw [partitionMass_factorization]
  simp [componentFactor, componentAllows, zeroMass]

theorem zeroMass_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (c : Column n α) :
    0 ≤ zeroMass π c := by
  rw [zeroMass_eq_partitionMass]
  exact partitionMass_nonneg π hπ _ c

theorem zeroMass_le_columnBound {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1) (c : Column n α) :
    zeroMass π c ≤ columnBound π c := by
  rw [zeroMass_eq_partitionMass]
  exact partitionMass_le_columnBound π hπ hsum _ c

/-- Repeated factors strictly lose mass when every factor belongs to `(0,1)`. -/
theorem repeated_product_bound_and_equality {α κ : Type*} [DecidableEq α]
    (S : Finset κ) (state : κ → α) (π : α → ℝ)
    (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1) :
    (∏ k ∈ S, π (state k)) ≤ ∏ a ∈ S.image state, π a ∧
    ((∏ k ∈ S, π (state k)) = (∏ a ∈ S.image state, π a) ↔
      Set.InjOn state S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
      have hinj : Set.InjOn state ((insert k S : Finset κ) : Set κ) ↔
          Set.InjOn state S ∧ state k ∉ S.image state := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            exact h (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
          · intro hm
            obtain ⟨b, hb, hbk⟩ := Finset.mem_image.mp hm
            have heq : b = k := h (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hbk
            exact hk (heq ▸ hb)
        · rintro ⟨h, hn⟩ a ha b hb hab
          by_cases hak : a = k
          · by_cases hbk : b = k
            · exact hak.trans hbk.symm
            · have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hbk
              exact (hn (Finset.mem_image.mpr ⟨b, hbS, hab.symm.trans (congrArg state hak)⟩)).elim
          · have haS : a ∈ S := (Finset.mem_insert.mp ha).resolve_left hak
            by_cases hbk : b = k
            · exact (hn (Finset.mem_image.mpr ⟨a, haS, hab.trans (congrArg state hbk)⟩)).elim
            · have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hbk
              exact h haS hbS hab
      rw [Finset.prod_insert hk, Finset.image_insert]
      by_cases hm : state k ∈ S.image state
      · rw [Finset.insert_eq_of_mem hm]
        have hprod : 0 < ∏ j ∈ S, π (state j) :=
          Finset.prod_pos fun j _ => hπ0 (state j)
        have hstrict : π (state k) * (∏ j ∈ S, π (state j)) <
            ∏ j ∈ S, π (state j) := by
          nlinarith [mul_pos (sub_pos.mpr (hπ1 (state k))) hprod]
        have hfinal := hstrict.trans_le ih.1
        refine ⟨le_of_lt hfinal, ?_⟩
        constructor
        · intro heq
          exact False.elim ((ne_of_lt hfinal) heq)
        · intro hi
          exact False.elim ((hinj.mp hi).2 hm)
      · rw [Finset.prod_insert hm]
        refine ⟨mul_le_mul_of_nonneg_left ih.1 (le_of_lt (hπ0 (state k))), ?_⟩
        constructor
        · intro heq
          exact hinj.mpr ⟨ih.2.mp (mul_left_cancel₀ (ne_of_gt (hπ0 (state k))) heq), hm⟩
        · intro hi
          rw [ih.2.mpr (hinj.mp hi).1]

theorem observed_states_image {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (component : Fin (n + 1) → κ) (c : Column n α)
    (state : κ → α) (hc : ColumnCompatible component c state) :
    (observedComponents component c).image state = columnSupport c := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨k, hk, hka⟩ := Finset.mem_image.mp ha
    obtain ⟨i, b, hik, hib⟩ := (mem_observedComponents component c k).1 hk
    have hkb : state k = b := by
      simpa [hik] using compatible_observation hc hib
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, i, ?_⟩
    exact hib.trans (congrArg some (hkb.symm.trans hka))
  · intro ha
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_image.mpr ⟨component i, ?_, compatible_observation hc hi⟩
    exact (mem_observedComponents component c _).2 ⟨i, a, rfl, hi⟩

theorem partitionMass_compatible_eq_iff {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α)
    (state : κ → α) (hc : ColumnCompatible component c state) :
    partitionMass π component c = columnBound π c ↔
      Set.InjOn state (observedComponents component c) := by
  rw [partitionMass_compatible_formula π hsum component c state hc]
  unfold columnBound
  rw [← observed_states_image component c state hc]
  exact (repeated_product_bound_and_equality
    (observedComponents component c) state π hπ0 hπ1).2

theorem partitionMass_eq_columnBound_iff {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c = columnBound π c ↔
      ∃ state, ColumnCompatible component c state ∧
        Set.InjOn state (observedComponents component c) := by
  constructor
  · intro heq
    have hex : ∃ state, ColumnCompatible component c state := by
      by_contra hn
      have hz := partitionMass_eq_zero_of_incompatible π component c hn
      have hp : 0 < columnBound π c :=
        Finset.prod_pos fun a _ => hπ0 a
      linarith
    obtain ⟨state, hc⟩ := hex
    exact ⟨state, hc,
      (partitionMass_compatible_eq_iff π hπ0 hπ1 hsum component c state hc).mp heq⟩
  · rintro ⟨state, hc, hi⟩
    exact (partitionMass_compatible_eq_iff π hπ0 hπ1 hsum component c state hc).mpr hi

theorem forestMixture_eq_iff_active {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h) (hweight : ∑ h, weight h = 1)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    forestMixture π weight component c = columnBound π c ↔
      ∀ h, 0 < weight h → partitionMass π (component h) c = columnBound π c := by
  constructor
  · intro heq
    have hnon : ∀ h, 0 ≤ weight h * (columnBound π c - partitionMass π (component h) c) := by
      intro h
      exact mul_nonneg (hw h) (sub_nonneg.mpr
        (partitionMass_le_columnBound π hπ hsum (component h) c))
    have hdef : (∑ h, weight h * (columnBound π c - partitionMass π (component h) c)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hweight, one_mul]
      change columnBound π c - forestMixture π weight component c = 0
      rw [heq, sub_self]
    intro h hp
    have hle : weight h * (columnBound π c - partitionMass π (component h) c) ≤
        ∑ j, weight j * (columnBound π c - partitionMass π (component j) c) :=
      Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ h)
    have hz : weight h * (columnBound π c - partitionMass π (component h) c) = 0 :=
      le_antisymm (by simpa [hdef] using hle) (hnon h)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hp))).symm
  · intro heq
    unfold forestMixture
    calc
      (∑ h, weight h * partitionMass π (component h) c) =
          ∑ h, weight h * columnBound π c := by
        apply Finset.sum_congr rfl
        intro h _
        by_cases hz : weight h = 0
        · simp [hz]
        · have hp : 0 < weight h := by
            by_contra hn
            exact hz (le_antisymm (le_of_not_gt hn) (hw h))
          rw [heq h hp]
      _ = (∑ h, weight h) * columnBound π c := (Finset.sum_mul _ _ _).symm
      _ = columnBound π c := by rw [hweight, one_mul]

theorem forestMixture_eq_columnBound_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h) (hweight : ∑ h, weight h = 1)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    forestMixture π weight component c = columnBound π c ↔
      ∀ h, 0 < weight h → ∃ state, ColumnCompatible (component h) c state ∧
        Set.InjOn state (observedComponents (component h) c) := by
  rw [forestMixture_eq_iff_active π (fun a => le_of_lt (hπ0 a)) hsum weight hw hweight component c]
  constructor
  · intro heq h hp
    exact (partitionMass_eq_columnBound_iff π hπ0 hπ1 hsum (component h) c).mp (heq h hp)
  · intro heq h hp
    exact (partitionMass_eq_columnBound_iff π hπ0 hπ1 hsum (component h) c).mpr (heq h hp)

/-- A shared mixture can attain every column bound simultaneously exactly when
one of its available partitions can attain all of them simultaneously. -/
theorem shared_saturation_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (component : H → Fin (n + 1) → κ) (A : Alignment n α) :
    (∃ weight : H → ℝ, (∀ h, 0 ≤ weight h) ∧ (∑ h, weight h) = 1 ∧
      ∀ c ∈ A, forestMixture π weight component c = columnBound π c) ↔
    ∃ h : H, ∀ c ∈ A, partitionMass π (component h) c = columnBound π c := by
  classical
  constructor
  · rintro ⟨weight, hw, hweight, hsat⟩
    have hex : ∃ h, 0 < weight h := by
      by_contra! hn
      have hz : ∀ h, weight h = 0 := fun h => le_antisymm (hn h) (hw h)
      have hzero : (∑ h, weight h) = 0 := by simp [hz]
      linarith
    obtain ⟨h, hp⟩ := hex
    refine ⟨h, ?_⟩
    intro c hc
    exact (forestMixture_eq_iff_active π hπ hsum weight hw hweight component c).mp
      (hsat c hc) h hp
  · rintro ⟨h, hsat⟩
    let weight : H → ℝ := fun j => if j = h then 1 else 0
    have hw : ∀ j, 0 ≤ weight j := by
      intro j
      dsimp [weight]
      split_ifs <;> norm_num
    have hweight : (∑ j, weight j) = 1 := by simp [weight]
    refine ⟨weight, hw, hweight, ?_⟩
    intro c hc
    simpa [forestMixture, weight, ite_mul] using hsat c hc

end TrivialAlignment
