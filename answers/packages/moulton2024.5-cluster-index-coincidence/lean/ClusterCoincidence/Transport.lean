import ClusterCoincidence.Main

/-! Restriction and injective transport of the actual maximal-child recursion. -/
namespace ClusterCoincidence
open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem esCoeff_rec_plain (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff F C x = (indicator (clean F C) x +
      ∑ D ∈ children F C, esCoeff F D x) / arity F C := by
  rw [esCoeff_rec, Finset.sum_attach (children F C) (fun D => esCoeff F D x)]

theorem children_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) :
    children (mapFamily f F) (C.map f) = mapFamily f (children F C) := by
  classical
  ext D
  constructor
  · intro hD
    obtain ⟨hDF, hDC, hmax⟩ := Finset.mem_filter.mp hD
    obtain ⟨E, hEF, rfl⟩ := Finset.mem_map.mp hDF
    apply Finset.mem_map.mpr
    refine ⟨E, Finset.mem_filter.mpr ⟨hEF, Finset.map_ssubset_map.mp hDC, ?_⟩, rfl⟩
    rintro ⟨B, hBF, hEB, hBC⟩
    apply hmax
    exact ⟨B.map f, Finset.mem_map.mpr ⟨B, hBF, rfl⟩,
      Finset.map_ssubset_map.mpr hEB, Finset.map_ssubset_map.mpr hBC⟩
  · intro hD
    obtain ⟨E, hE, rfl⟩ := Finset.mem_map.mp hD
    obtain ⟨hEF, hEC, hmax⟩ := Finset.mem_filter.mp hE
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_map.mpr ⟨E, hEF, rfl⟩,
      Finset.map_ssubset_map.mpr hEC, ?_⟩
    rintro ⟨B, hBF, hEB, hBC⟩
    obtain ⟨A, hAF, rfl⟩ := Finset.mem_map.mp hBF
    exact hmax ⟨A, hAF, Finset.map_ssubset_map.mp hEB, Finset.map_ssubset_map.mp hBC⟩

theorem clean_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) :
    clean (mapFamily f F) (C.map f) = (clean F C).map f := by
  classical
  have hu : (mapFamily f (children F C)).biUnion id =
      ((children F C).biUnion id).map f := by
    ext x
    simp only [Finset.mem_biUnion, mapFamily, Finset.mem_map,
      Finset.mapEmbedding_apply, Function.Embedding.coeFn_mk, id_eq]
    aesop
  unfold clean
  rw [children_map, hu, Finset.map_sdiff]

theorem arity_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) :
    arity (mapFamily f F) (C.map f) = arity F C := by
  rw [arity, children_map, clean_map]
  simp [arity, mapFamily]

theorem indicator_map (f : α ↪ β) (C : Finset α) (x : α) :
    indicator (C.map f) (f x) = indicator C x := by simp [indicator]

theorem uniformCoeff_map (f : α ↪ β) (C : Finset α) (x : α) :
    uniformCoeff (C.map f) (f x) = uniformCoeff C x := by
  simp [uniformCoeff, indicator_map]

/-- Injective relabelling preserves the source recurrence exactly. -/
theorem esCoeff_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff (mapFamily f F) (C.map f) (f x) = esCoeff F C x := by
  classical
  have aux : ∀ n : ℕ, ∀ C : Finset α, C.card = n → ∀ x,
      esCoeff (mapFamily f F) (C.map f) (f x) = esCoeff F C x := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih C hcard x
    rw [esCoeff_rec_plain, esCoeff_rec_plain, arity_map, clean_map,
      indicator_map, children_map]
    have hsum : (∑ D ∈ mapFamily f (children F C),
        esCoeff (mapFamily f F) D (f x)) = ∑ D ∈ children F C, esCoeff F D x := by
      unfold mapFamily
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro D hD
      apply ih D.card
      · rw [← hcard]
        exact Finset.card_lt_card (child_ssubset hD)
      · rfl
    rw [hsum]
  exact aux C.card C rfl x

theorem children_congr_below (F G : Finset (Finset α)) (C : Finset α)
    (h : ∀ D, D ⊂ C → (D ∈ F ↔ D ∈ G)) : children F C = children G C := by
  classical
  ext D
  constructor
  · intro hD
    obtain ⟨hDF, hDC, hmax⟩ := Finset.mem_filter.mp hD
    refine Finset.mem_filter.mpr ⟨(h D hDC).mp hDF, hDC, ?_⟩
    rintro ⟨E, hEG, hDE, hEC⟩
    exact hmax ⟨E, (h E hEC).mpr hEG, hDE, hEC⟩
  · intro hD
    obtain ⟨hDG, hDC, hmax⟩ := Finset.mem_filter.mp hD
    refine Finset.mem_filter.mpr ⟨(h D hDC).mpr hDG, hDC, ?_⟩
    rintro ⟨E, hEF, hDE, hEC⟩
    exact hmax ⟨E, (h E hEC).mp hEF, hDE, hEC⟩

/-- Coefficients depend only on clusters below their own cluster. -/
theorem esCoeff_congr_below (F G : Finset (Finset α)) (C : Finset α)
    (h : ∀ D, D ⊆ C → (D ∈ F ↔ D ∈ G)) (x : α) :
    esCoeff F C x = esCoeff G C x := by
  classical
  have aux : ∀ n : ℕ, ∀ D : Finset α, D.card = n → D ⊆ C → ∀ x,
      esCoeff F D x = esCoeff G D x := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih D hcard hDC x
    have hc : children F D = children G D := children_congr_below F G D
      (fun E hED => h E (Finset.Subset.trans (Finset.ssubset_iff_subset_ne.mp hED).1 hDC))
    have hcl : clean F D = clean G D := by simp only [clean, hc]
    have ha : arity F D = arity G D := by simp only [arity, hc, hcl]
    rw [esCoeff_rec_plain, esCoeff_rec_plain, ha, hcl]
    have hsum : (∑ E ∈ children F D, esCoeff F E x) =
        ∑ E ∈ children G D, esCoeff G E x := by
      rw [← hc]
      apply Finset.sum_congr rfl
      intro E hE
      apply ih E.card
      · rw [← hcard]
        exact Finset.card_lt_card (child_ssubset hE)
      · rfl
      · exact Finset.Subset.trans (Finset.ssubset_iff_subset_ne.mp (child_ssubset hE)).1 hDC
    rw [hsum]
  exact aux C.card C rfl (Finset.Subset.refl C) x

theorem esCoeff_restrict (F : Finset (Finset α)) (C : Finset α) (x : α) :
    esCoeff (F.filter (fun D => D ⊆ C)) C x = esCoeff F C x := by
  apply esCoeff_congr_below
  intro D hD
  simp [hD]

theorem triplePairs_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) :
    triplePairs (mapFamily f F) (C.map f) = mapFamily f (triplePairs F C) := by
  simp [triplePairs, mapFamily, Finset.filter_map, Function.comp_def]

theorem pairDegree_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) (x : α) :
    pairDegree (mapFamily f F) (C.map f) (f x) = pairDegree F C x := by
  rw [pairDegree, triplePairs_map]
  simp [pairDegree, mapFamily, Finset.filter_map, Function.comp_def]

theorem tripleCenter_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) (x : α) :
    TripleCenter (mapFamily f F) (C.map f) (f x) ↔ TripleCenter F C x := by
  simp only [TripleCenter, pairDegree_map, triplePairs_map]
  simp [mapFamily]

theorem rankThreeDefect_map (f : α ↪ β) (F : Finset (Finset α)) (C : Finset α) (x : α) :
    rankThreeDefect (mapFamily f F) (C.map f) (f x) = rankThreeDefect F C x := by
  simp only [rankThreeDefect, tripleCenter_map, triplePairs_map, indicator_map]
  simp [mapFamily] <;> split_ifs <;> rfl

theorem triplePairs_congr_below (F G : Finset (Finset α)) (C : Finset α)
    (h : ∀ D, D ⊆ C → (D ∈ F ↔ D ∈ G)) : triplePairs F C = triplePairs G C := by
  classical
  ext D
  simp only [triplePairs, Finset.mem_filter]
  constructor
  · rintro ⟨hDF, hcard, hDC⟩
    exact ⟨(h D hDC).mp hDF, hcard, hDC⟩
  · rintro ⟨hDG, hcard, hDC⟩
    exact ⟨(h D hDC).mpr hDG, hcard, hDC⟩

theorem rankThreeDefect_restrict (F : Finset (Finset α)) (C : Finset α) (x : α) :
    rankThreeDefect (F.filter (fun D => D ⊆ C)) C x = rankThreeDefect F C x := by
  have h : triplePairs (F.filter (fun D => D ⊆ C)) C = triplePairs F C :=
    triplePairs_congr_below _ _ C (fun D hD => by simp [hD])
  have hc : TripleCenter (F.filter (fun D => D ⊆ C)) C x ↔ TripleCenter F C x := by
    simp only [TripleCenter, pairDegree, h]
  have he : (if TripleCenter (F.filter (fun D => D ⊆ C)) C x then (3 : ℝ) else 0) =
      if TripleCenter F C x then 3 else 0 := by
    by_cases ht : TripleCenter F C x
    · rw [if_pos (hc.mpr ht), if_pos ht]
    · rw [if_neg (mt hc.mp ht), if_neg ht]
  simp only [rankThreeDefect, he, h]

theorem triplePairs_restrict (F : Finset (Finset α)) (C : Finset α) :
    triplePairs (F.filter (fun D => D ⊆ C)) C = triplePairs F C :=
  triplePairs_congr_below _ _ C (fun D hD => by simp [hD])

theorem tripleCenter_restrict (F : Finset (Finset α)) (C : Finset α) (x : α) :
    TripleCenter (F.filter (fun D => D ⊆ C)) C x ↔ TripleCenter F C x := by
  simp only [TripleCenter, pairDegree, triplePairs_restrict]

theorem rankThreeDefect_support (F : Finset (Finset α)) (C : Finset α) (x : α)
    (hx : x ∉ C) : rankThreeDefect F C x = 0 := by
  simp [rankThreeDefect, TripleCenter, indicator, hx]

end ClusterCoincidence
