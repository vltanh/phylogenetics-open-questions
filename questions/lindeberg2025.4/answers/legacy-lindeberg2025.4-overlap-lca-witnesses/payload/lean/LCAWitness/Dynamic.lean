import LCAWitness.SetWitness

namespace LCAWitness
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem atMost_minOption (a b : Option ℕ) (k : ℕ) :
    AtMost (minOption a b) k ↔ AtMost a k ∨ AtMost b k := by
  cases a <;> cases b <;> simp [minOption, AtMost, min_le_iff]

theorem atMost_add_one (a : Option ℕ) (k : ℕ) :
    AtMost (a.map (fun n => n + 1)) k ↔ ∃ j, AtMost a j ∧ j + 1 ≤ k := by
  cases a with
  | none => simp [AtMost]
  | some n =>
    simp only [Option.map_some, AtMost, Option.some.injEq]
    constructor
    · rintro ⟨j, rfl, hj⟩
      exact ⟨n, ⟨n, rfl, le_rfl⟩, hj⟩
    · rintro ⟨j, ⟨v, rfl, hv⟩, hjk⟩
      exact ⟨n + 1, rfl, by omega⟩

theorem sdiff_subset_union (S M C : Finset ι) :
    S \ M ⊆ C ↔ S ⊆ M ∪ C := by
  constructor
  · intro h i hi
    by_cases hm : i ∈ M
    · exact mem_union_left _ hm
    · exact mem_union_right _ (h (mem_sdiff.mpr ⟨hi, hm⟩))
  · intro h i hi
    rcases mem_union.mp (h (mem_sdiff.mp hi).1) with hm | hc
    · exact False.elim ((mem_sdiff.mp hi).2 hm)
    · exact hc

theorem minCover_correct (mask : α → Finset ι) (xs : List α) (S : Finset ι) (k : ℕ) :
    AtMost (minCover mask xs S) k ↔
      ∃ ys ∈ selections xs, S ⊆ coverage mask ys ∧ ys.length ≤ k := by
  induction xs generalizing S k with
  | nil =>
    by_cases hS : S = ∅ <;> simp [minCover, selections, coverage, AtMost, hS]
  | cons x xs ih =>
    rw [minCover, atMost_minOption, atMost_add_one]
    constructor
    · rintro (hskip | ⟨j, htake, hjk⟩)
      · obtain ⟨ys, hys, hcover, hlen⟩ := (ih S k).mp hskip
        exact ⟨ys, mem_union_left _ hys, hcover, hlen⟩
      · obtain ⟨ys, hys, hcover, hlen⟩ := (ih (S \ mask x) j).mp htake
        refine ⟨x :: ys, mem_union_right _ (mem_image.mpr ⟨ys, hys, rfl⟩), ?_, ?_⟩
        · exact (sdiff_subset_union S (mask x) (coverage mask ys)).mp hcover
        · simp only [List.length_cons]
          omega
    · rintro ⟨ys, hys, hcover, hlen⟩
      rcases mem_union.mp hys with hskip | htake
      · exact Or.inl ((ih S k).mpr ⟨ys, hskip, hcover, hlen⟩)
      · obtain ⟨zs, hzs, rfl⟩ := mem_image.mp htake
        refine Or.inr ⟨zs.length, (ih (S \ mask x) zs.length).mpr ?_, ?_⟩
        · exact ⟨zs, hzs, (sdiff_subset_union S (mask x) (coverage mask zs)).mpr hcover,
            le_rfl⟩
        · simpa only [List.length_cons] using hlen

theorem minCover_some_spec (mask : α → Finset ι) (xs : List α) (S : Finset ι) (k : ℕ)
    (hk : minCover mask xs S = some k) :
    (∃ ys ∈ selections xs, S ⊆ coverage mask ys ∧ ys.length = k) ∧
      ∀ ys ∈ selections xs, S ⊆ coverage mask ys → k ≤ ys.length := by
  have hbound : ∀ ys ∈ selections xs, S ⊆ coverage mask ys → k ≤ ys.length := by
    intro ys hys hcov
    have h := (minCover_correct mask xs S ys.length).mpr ⟨ys, hys, hcov, le_rfl⟩
    simpa [AtMost, hk] using h
  have hself : AtMost (minCover mask xs S) k := ⟨k, hk, le_rfl⟩
  obtain ⟨ys, hys, hcov, hlen⟩ := (minCover_correct mask xs S k).mp hself
  exact ⟨⟨ys, hys, hcov, le_antisymm hlen (hbound ys hys hcov)⟩, hbound⟩

theorem minCover_none_iff (mask : α → Finset ι) (xs : List α) (S : Finset ι) :
    minCover mask xs S = none ↔
      ¬ ∃ ys ∈ selections xs, S ⊆ coverage mask ys := by
  constructor
  · intro hnone
    rintro ⟨ys, hys, hcov⟩
    have h := (minCover_correct mask xs S ys.length).mpr ⟨ys, hys, hcov, le_rfl⟩
    simpa [AtMost, hnone] using h
  · intro h
    cases hb : minCover mask xs S with
    | none => rfl
    | some k =>
      obtain ⟨⟨ys, hys, hcov, _⟩, _⟩ := minCover_some_spec mask xs S k hb
      exact False.elim (h ⟨ys, hys, hcov⟩)

theorem selections_subset {xs ys : List α} (hys : ys ∈ selections xs) :
    ∀ x ∈ ys, x ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := mem_singleton.mp hys
    subst ys
    simp
  | cons x xs ih =>
    rcases mem_union.mp hys with h | h
    · intro a ha
      exact List.mem_cons_of_mem _ (ih h a ha)
    · obtain ⟨zs, hzs, rfl⟩ := mem_image.mp h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hzs a ha)

theorem selections_nodup {xs ys : List α} (hx : xs.Nodup)
    (hys : ys ∈ selections xs) : ys.Nodup := by
  induction xs generalizing ys with
  | nil =>
    have hy : ys = [] := mem_singleton.mp hys
    subst ys
    simp
  | cons x xs ih =>
    have hx' := List.nodup_cons.mp hx
    rcases mem_union.mp hys with h | h
    · exact ih hx'.2 h
    · obtain ⟨zs, hzs, rfl⟩ := mem_image.mp h
      exact List.nodup_cons.mpr ⟨fun hz => hx'.1 (selections_subset hzs x hz), ih hx'.2 hzs⟩

theorem select_every_subset {xs : List α} {A : Finset α} (hA : A ⊆ xs.toFinset) :
    ∃ ys ∈ selections xs, ys.toFinset = A := by
  induction xs generalizing A with
  | nil =>
    have hnil : A = ∅ := by simpa using hA
    subst A
    exact ⟨[], mem_singleton_self _, rfl⟩
  | cons x xs ih =>
    by_cases hx : x ∈ A
    · have hrem : A.erase x ⊆ xs.toFinset := by
        intro a ha
        have hmem : a = x ∨ a ∈ xs := by
          simpa only [List.toFinset_cons, mem_insert, List.mem_toFinset] using
            hA (mem_erase.mp ha).2
        rcases hmem with heq | hmem
        · exact False.elim ((mem_erase.mp ha).1 heq)
        · exact List.mem_toFinset.mpr hmem
      obtain ⟨ys, hys, heq⟩ := ih hrem
      refine ⟨x :: ys, mem_union_right _ (mem_image.mpr ⟨ys, hys, rfl⟩), ?_⟩
      simp only [List.toFinset_cons, heq, insert_erase hx]
    · have hrem : A ⊆ xs.toFinset := by
        intro a ha
        have hm := hA ha
        rw [List.toFinset_cons] at hm
        rcases mem_insert.mp hm with rfl | hm
        · exact False.elim (hx ha)
        · exact hm
      obtain ⟨ys, hys, heq⟩ := ih hrem
      exact ⟨ys, mem_union_left _ hys, heq⟩

theorem coverage_mem (mask : α → Finset ι) (ys : List α) (i : ι) :
    i ∈ coverage mask ys ↔ ∃ x ∈ ys, i ∈ mask x := by
  induction ys with
  | nil => simp [coverage]
  | cons x xs ih =>
    simp only [coverage, mem_union, ih, List.mem_cons]
    aesop

theorem obstruction_coverage_iff (B : Finset (Finset α)) (ys : List α) :
    univ ⊆ coverage (obstructionMask B) ys ↔
      ∀ D ∈ B, ¬ ys.toFinset ⊆ D := by
  constructor
  · intro h D hD hsub
    have hcov := h (mem_univ (⟨D, hD⟩ : {D // D ∈ B}))
    obtain ⟨x, hx, hmask⟩ := (coverage_mem (obstructionMask B) ys ⟨D, hD⟩).mp hcov
    exact (mem_filter.mp hmask).2 (hsub (List.mem_toFinset.mpr hx))
  · intro h D _
    have hn : ¬ ys.toFinset ⊆ D.1 := h D.1 D.2
    have hex : ∃ x ∈ ys.toFinset, x ∉ D.1 := by
      by_contra no
      apply hn
      intro x hx
      by_contra nx
      exact no ⟨x, hx, nx⟩
    obtain ⟨x, hx, hnot⟩ := hex
    apply (coverage_mem (obstructionMask B) ys D).mpr
    exact ⟨x, List.mem_toFinset.mp hx, mem_filter.mpr ⟨mem_univ _, hnot⟩⟩

/-- Exact source witness optimization. Nonempty B enforces nonempty witnesses;
for empty B the answer is one iff U is nonempty, handled separately. -/
theorem witness_dp_correct (U : Finset α) (B : Finset (Finset α)) (xs : List α)
    (hx : xs.Nodup) (hxs : xs.toFinset = U) (hB : B.Nonempty) (k : ℕ) :
    AtMost (minCover (obstructionMask B) xs univ) k ↔
      ∃ A, Witness U B A ∧ A.card ≤ k := by
  rw [minCover_correct]
  constructor
  · rintro ⟨ys, hys, hcover, hlen⟩
    have hav := (obstruction_coverage_iff B ys).mp hcover
    have hn : ys.toFinset.Nonempty := by
      obtain ⟨D, hD⟩ := hB
      by_contra hempty
      have he : ys.toFinset = ∅ := not_nonempty_iff_eq_empty.mp hempty
      exact hav D hD (by simp [he])
    have hsub : ys.toFinset ⊆ U := by
      intro a ha
      rw [← hxs]
      exact List.mem_toFinset.mpr (selections_subset hys a (List.mem_toFinset.mp ha))
    refine ⟨ys.toFinset, ⟨hn, hsub, hav⟩, ?_⟩
    have hcard : ys.toFinset.card = ys.length := List.toFinset_card_of_nodup (selections_nodup hx hys)
    simpa only [hcard] using hlen
  · rintro ⟨A, hA, hcard⟩
    have hsub : A ⊆ xs.toFinset := by simpa only [hxs] using hA.2.1
    obtain ⟨ys, hys, heq⟩ := select_every_subset hsub
    refine ⟨ys, hys, ?_, ?_⟩
    · apply (obstruction_coverage_iff B ys).mpr
      simpa only [heq] using hA.2.2
    · have hlen : ys.toFinset.card = ys.length := List.toFinset_card_of_nodup (selections_nodup hx hys)
      rw [heq] at hlen
      omega

theorem dp_state_count (m q : ℕ) :
    Fintype.card (Fin (m + 1) × Finset (Fin q)) = (m + 1) * 2 ^ q := by
  simp

end LCAWitness
