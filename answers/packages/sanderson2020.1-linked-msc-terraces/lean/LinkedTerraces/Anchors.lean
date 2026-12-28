import LinkedTerraces.MSC

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace LinkedTerraces

variable {R E F : Type*} [Fintype R] [Fintype E] [Fintype F]

theorem mem_row_support (A : Matrix R E ℝ) (i : R) (e : E) :
    e ∈ rowSupport A i ↔ A i e = 1 := by
  classical
  simp [rowSupport]

theorem mem_column_support (A : Matrix R E ℝ) (e : E) (i : R) :
    i ∈ columnSupport A e ↔ A i e = 1 := by
  classical
  simp [columnSupport]

theorem mem_principal_upper (A : Matrix R E ℝ) (i j : R) :
    j ∈ principalUpper A i ↔ rowSupport A i ⊆ rowSupport A j := by
  classical
  simp [principalUpper]

theorem nested_columns_rows_total {A : Matrix R E ℝ} (hA : NestedColumns A) (i j : R) :
    rowSupport A i ⊆ rowSupport A j ∨ rowSupport A j ⊆ rowSupport A i := by
  classical
  by_cases hij : rowSupport A i ⊆ rowSupport A j
  · exact Or.inl hij
  · right
    by_contra hji
    obtain ⟨e, hei, hej⟩ := Finset.not_subset.1 hij
    obtain ⟨f, hfj, hfi⟩ := Finset.not_subset.1 hji
    have hie : i ∈ columnSupport A e := by simpa only [mem_column_support, mem_row_support] using hei
    have hjf : j ∈ columnSupport A f := by simpa only [mem_column_support, mem_row_support] using hfj
    rcases hA e f with h | h
    · exact hfi (by simpa only [mem_column_support, mem_row_support] using h hie)
    · exact hej (by simpa only [mem_column_support, mem_row_support] using h hjf)

/-- Every visible column of a nested family is a principal upper set of the row preorder. -/
theorem column_is_principal {A : Matrix R E ℝ} (hA : NestedColumns A) (e : E)
    (hne : (columnSupport A e).Nonempty) :
    ∃ i, columnSupport A e = principalUpper A i := by
  classical
  obtain ⟨i, hi, hmin⟩ := (columnSupport A e).exists_min_image
    (fun i => (rowSupport A i).card) hne
  refine ⟨i, ?_⟩
  ext j
  rw [mem_principal_upper]
  constructor
  · intro hj
    rcases nested_columns_rows_total hA i j with h | h
    · exact h
    · have he : rowSupport A j = rowSupport A i :=
        Finset.eq_of_subset_of_card_le h (hmin j hj)
      rw [he]
  · intro h
    have hei : e ∈ rowSupport A i := by
      simpa only [mem_column_support, mem_row_support] using hi
    simpa only [mem_column_support, mem_row_support] using h hei

/-- Conversely, every row's principal upper set occurs as a column when all rows are visible. -/
theorem principal_is_column {A : Matrix R E ℝ} (hA : NestedColumns A)
    (hrow : ∀ i, ∃ e, A i e = 1) (i : R) :
    ∃ e, columnSupport A e = principalUpper A i := by
  classical
  have hne : (rowSupport A i).Nonempty := by
    obtain ⟨e, he⟩ := hrow i
    exact ⟨e, (mem_row_support A i e).2 he⟩
  obtain ⟨e, hei, hmin⟩ := (rowSupport A i).exists_min_image
    (fun e => (columnSupport A e).card) hne
  refine ⟨e, ?_⟩
  ext j
  rw [mem_principal_upper]
  constructor
  · intro hje
    intro f hfi
    by_contra hfj
    have hjf : j ∉ columnSupport A f := by
      simpa only [mem_column_support, mem_row_support] using hfj
    rcases hA e f with h | h
    · exact hjf (h hje)
    · have heq : columnSupport A f = columnSupport A e :=
        Finset.eq_of_subset_of_card_le h (hmin f hfi)
      exact hjf (heq.symm ▸ hje)
  · intro h
    simpa only [mem_column_support, mem_row_support] using h hei

theorem binary_column_eq_of_support {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) {e : E} {f : F}
    (he : columnSupport A e = columnSupport B f) : (fun i => A i e) = fun i => B i f := by
  funext i
  have hm : A i e = 1 ↔ B i f = 1 := by
    rw [← mem_column_support, ← mem_column_support, he]
  rcases hA i e with h | h
  · rw [h]
    rcases hB i f with hb | hb
    · exact hb.symm
    · have := hm.2 hb
      rw [h] at this
      norm_num at this
  · rw [h, hm.1 h]

theorem equal_row_order_cones {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1)
    (hord : ∀ i j, rowSupport A i ⊆ rowSupport A j ↔ rowSupport B i ⊆ rowSupport B j) :
    ColumnCone A = ColumnCone B := by
  classical
  have hprincipal : ∀ i, principalUpper A i = principalUpper B i := by
    intro i
    ext j
    simpa only [mem_principal_upper] using hord i j
  have hcolsAB : ∀ e, (fun i => A i e) ∈ ColumnCone B := by
    intro e
    by_cases hne : (columnSupport A e).Nonempty
    · obtain ⟨i, hi⟩ := column_is_principal hcA e hne
      obtain ⟨f, hf⟩ := principal_is_column hcB hrB i
      have heq : columnSupport A e = columnSupport B f := by rw [hi, hf, hprincipal]
      rw [binary_column_eq_of_support hA hB heq]
      exact column_in_cone B f
    · have hz : (fun i => A i e) = 0 := by
        funext i
        rcases hA i e with h | h
        · exact h
        · exact False.elim (hne ⟨i, (mem_column_support A e i).2 h⟩)
      rw [hz]
      exact ⟨0, (fun _ => le_rfl), by simp⟩
  have hcolsBA : ∀ f, (fun i => B i f) ∈ ColumnCone A := by
    intro f
    by_cases hne : (columnSupport B f).Nonempty
    · obtain ⟨i, hi⟩ := column_is_principal hcB f hne
      obtain ⟨e, he⟩ := principal_is_column hcA hrA i
      have heq : columnSupport A e = columnSupport B f := by rw [he, hi, hprincipal]
      rw [← binary_column_eq_of_support hA hB heq]
      exact column_in_cone A e
    · have hz : (fun i => B i f) = 0 := by
        funext i
        rcases hB i f with h | h
        · exact h
        · exact False.elim (hne ⟨i, (mem_column_support B f i).2 h⟩)
      rw [hz]
      exact ⟨0, (fun _ => le_rfl), by simp⟩
  obtain ⟨C, hC, heC⟩ := columns_factorization hcolsAB
  obtain ⟨D, hD, heD⟩ := columns_factorization hcolsBA
  exact certificate_cones ⟨C, D, hC, hD, heC, heD⟩

theorem row_subset_coordinates {A : Matrix R E ℝ} (hA : Binary A)
    {i j : R} (hij : rowSupport A i ⊆ rowSupport A j)
    {x : E → ℝ} (hx : Nonnegative x) : A.mulVec x i ≤ A.mulVec x j := by
  classical
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_le_sum
  intro e he
  change A i e * x e ≤ A j e * x e
  rcases hA i e with hi | hi
  · rw [hi, zero_mul]
    exact mul_nonneg (binary_nonnegative hA j e) (hx e)
  · have hj : A j e = 1 := (mem_row_support A j e).1 (hij ((mem_row_support A i e).2 hi))
    rw [hi, hj]

theorem row_strict_coordinates {A : Matrix R E ℝ} (hA : Binary A)
    {i j : R} (hij : rowSupport A i ⊂ rowSupport A j)
    {x : E → ℝ} (hx : Positive x) : A.mulVec x i < A.mulVec x j := by
  classical
  have hsub : rowSupport A i ⊆ rowSupport A j := hij.le
  obtain ⟨e, hej, hei⟩ := Finset.not_subset.1 (not_le_of_gt hij)
  have hstrict : A i e * x e < A j e * x e := by
    have hj : A j e = 1 := (mem_row_support A j e).1 hej
    have hi : A i e = 0 := (hA i e).resolve_right (fun hi => hei ((mem_row_support A i e).2 hi))
    simpa only [hi, hj, zero_mul, one_mul] using hx e
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_lt_sum
  · intro f hf
    change A i f * x f ≤ A j f * x f
    rcases hA i f with hi | hi
    · rw [hi, zero_mul]
      exact mul_nonneg (binary_nonnegative hA j f) (hx f).le
    · have hj : A j f = 1 := (mem_row_support A j f).1 (hsub ((mem_row_support A i f).2 hi))
      rw [hi, hj]
  · exact ⟨e, Finset.mem_univ e, hstrict⟩

/-- One positive observation vector exactly records the ordered blocks of a nested-column model. -/
theorem nested_coordinate_order {A : Matrix R E ℝ} (hA : Binary A) (hc : NestedColumns A)
    {x : E → ℝ} (hx : Positive x) (i j : R) :
    A.mulVec x i ≤ A.mulVec x j ↔ rowSupport A i ⊆ rowSupport A j := by
  constructor
  · intro h
    rcases nested_columns_rows_total hc i j with hsub | hsub
    · exact hsub
    · by_contra hn
      have hs : rowSupport A j ⊂ rowSupport A i := lt_of_le_not_ge hsub hn
      exact (not_le_of_gt (row_strict_coordinates hA hs hx)) h
  · intro h
    exact row_subset_coordinates hA h (fun e => (hx e).le)

theorem nested_images_iff_order {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1) :
    PositiveImage A = PositiveImage B ↔
      ∀ i j, rowSupport A i ⊆ rowSupport A j ↔ rowSupport B i ⊆ rowSupport B j := by
  constructor
  · intro h
    let x : E → ℝ := fun _ => 1
    have hx : Positive x := fun _ => by norm_num
    have hm : A.mulVec x ∈ PositiveImage B := h ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, he⟩ := hm
    intro i j
    rw [← nested_coordinate_order hA hcA hx, ← nested_coordinate_order hB hcB hy, he]
  · intro h
    exact (positive_images_iff_cones hA hB).2 (equal_row_order_cones hA hB hcA hcB hrA hrB h)

theorem nested_common_point_equal {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1)
    {t : R → ℝ} (htA : t ∈ PositiveImage A) (htB : t ∈ PositiveImage B) :
    PositiveImage A = PositiveImage B := by
  obtain ⟨x, hx, heA⟩ := htA
  obtain ⟨y, hy, heB⟩ := htB
  apply (nested_images_iff_order hA hB hcA hcB hrA hrB).2
  intro i j
  rw [← nested_coordinate_order hA hcA hx, ← nested_coordinate_order hB hcB hy, heA, heB]

theorem nested_images_equal_or_disjoint {A : Matrix R E ℝ} {B : Matrix R F ℝ}
    (hA : Binary A) (hB : Binary B) (hcA : NestedColumns A) (hcB : NestedColumns B)
    (hrA : ∀ i, ∃ e, A i e = 1) (hrB : ∀ i, ∃ e, B i e = 1) :
    PositiveImage A = PositiveImage B ∨ Disjoint (PositiveImage A) (PositiveImage B) := by
  by_cases h : ∃ t, t ∈ PositiveImage A ∧ t ∈ PositiveImage B
  · obtain ⟨t, htA, htB⟩ := h
    exact Or.inl (nested_common_point_equal hA hB hcA hcB hrA hrB htA htB)
  · right
    rw [Set.disjoint_left]
    intro t htA htB
    exact h ⟨t, htA, htB⟩

/-- In an actual tree, anchor-containing clades form a chain; off-path columns are zero. -/
theorem anchor_incidence_nested {α : Type*} [Fintype α] [DecidableEq α]
    (T : Hierarchy α) (a b : α) (c : R → α) :
    NestedColumns (tripleIncidence T (fun _ => a) (fun _ => b) c) := by
  classical
  let A := tripleIncidence T (fun _ => a) (fun _ => b) c
  have hm : ∀ (e : InternalEdge T) (i : R),
      i ∈ columnSupport A e ↔ separates e.val a b (c i) := by
    intro e i
    by_cases hs : separates e.val a b (c i)
    · simp [A, mem_column_support, tripleIncidence, hs]
    · simp [A, mem_column_support, tripleIncidence, hs]
  intro e f
  by_cases he : a ∈ e.val ∧ b ∈ e.val
  · by_cases hf : a ∈ f.val ∧ b ∈ f.val
    · rcases anchor_ancestors_chain T e.property.1 f.property.1 he.1 hf.1 with h | h
      · right
        intro i hi
        have hs := (hm f i).1 hi
        exact (hm e i).2 ⟨he.1, he.2, fun hc => hs.2.2 (h hc)⟩
      · left
        intro i hi
        have hs := (hm e i).1 hi
        exact (hm f i).2 ⟨hf.1, hf.2, fun hc => hs.2.2 (h hc)⟩
    · right
      intro i hi
      have hs := (hm f i).1 hi
      exact False.elim (hf ⟨hs.1, hs.2.1⟩)
  · left
    intro i hi
    have hs := (hm e i).1 hi
    exact False.elim (he ⟨hs.1, hs.2.1⟩)

/-- Complete anchor-cover terrace classes are exactly their ordered outgroup blocks. -/
theorem anchor_families_iff_order {α : Type*} [Fintype α] [DecidableEq α]
    (T U : Hierarchy α) (a b : α) (c : R → α) (hab : a ≠ b)
    (hT : ∀ i, ∃ C ∈ T.clusters, separates C a b (c i))
    (hU : ∀ i, ∃ C ∈ U.clusters, separates C a b (c i)) :
    ProbabilityFamily (fun _ => 0) (tripleIncidence T (fun _ => a) (fun _ => b) c) =
      ProbabilityFamily (fun _ => 0) (tripleIncidence U (fun _ => a) (fun _ => b) c) ↔
    ∀ i j,
      rowSupport (tripleIncidence T (fun _ => a) (fun _ => b) c) i ⊆
          rowSupport (tripleIncidence T (fun _ => a) (fun _ => b) c) j ↔
      rowSupport (tripleIncidence U (fun _ => a) (fun _ => b) c) i ⊆
          rowSupport (tripleIncidence U (fun _ => a) (fun _ => b) c) j := by
  rw [fixed_labels_family_iff]
  exact nested_images_iff_order (tree_incidence_binary T _ _ _) (tree_incidence_binary U _ _ _)
    (anchor_incidence_nested T a b c) (anchor_incidence_nested U a b c)
    (resolved_row_visible T _ _ _ (fun _ => hab) hT)
    (resolved_row_visible U _ _ _ (fun _ => hab) hU)

end LinkedTerraces
