module
public import DecodingAttribution.Defs

@[expose] public noncomputable section
namespace DecodingAttribution

private lemma trace_count {m : ℕ} (A : Alignment m) (i : Fin m) (x : ℕ) :
    (rowTrace i A).count x = (A.filter fun C => decide ((i, x) ∈ C)).length := by
  induction A with
  | nil => simp [rowTrace]
  | cons C rest ih =>
    let L := (C.filter fun p => p.1 = i).toList
    have nodup : (L.map Prod.snd).Nodup := by
      apply List.Nodup.map_on _ (Finset.nodup_toList _)
      intro p hp q hq eq
      simp only [Finset.mem_toList, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) eq
    have mem : x ∈ L.map Prod.snd ↔ (i, x) ∈ C := by
      constructor
      · intro h
        obtain ⟨p, hp, hx⟩ := List.mem_map.mp h
        simp only [L, Finset.mem_toList, Finset.mem_filter] at hp
        exact (show p = (i, x) from Prod.ext hp.2 hx) ▸ hp.1
      · intro h
        exact List.mem_map.mpr ⟨(i, x), by simp [L, h], rfl⟩
    change ((L.map Prod.snd) ++ rowTrace i rest).count x = _
    rw [List.count_append, ih, List.filter_cons]
    by_cases h : (i, x) ∈ C
    · simp [List.count_eq_one_of_mem nodup (mem.mpr h), h, Nat.add_comm]
    · simp [List.count_eq_zero.mpr (mt mem.mp h), h]

theorem refinement_valid {m : ℕ} (lengths : Counts m) (R : Alignment m) (hR : Valid lengths R)
    (parts : Column m → Alignment m)
    (sub : ∀ C ∈ R, ∀ D ∈ parts C, D.Nonempty ∧ D ⊆ C)
    (one : ∀ C ∈ R, ∀ p ∈ C, ((parts C).filter fun D => decide (p ∈ D)).length = 1) :
    Valid lengths (R.flatMap parts) := by
  constructor
  · intro D hD
    obtain ⟨C, hC, h⟩ := List.mem_flatMap.mp hD
    obtain ⟨hne, hs⟩ := sub C hC D h
    exact ⟨hne, fun p hp q hq => (hR.1 C hC).2 p (hs hp) q (hs hq)⟩
  · intro i
    rw [← hR.2 i]
    unfold rowTrace
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro C hC
    have perm : (rowTrace i (parts C)).Perm (rowTrace i [C]) := by
      apply List.perm_iff_count.mpr
      intro x
      rw [trace_count, trace_count]
      by_cases h : (i, x) ∈ C
      · simp [one C hC _ h, h]
      · have empty : ((parts C).filter fun D => decide ((i, x) ∈ D)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro D hD hp
          exact h ((sub C hC D hD).2 (of_decide_eq_true hp))
        simp [empty, h]
    change rowTrace i (parts C) = _
    simp only [rowTrace, List.flatMap_cons, List.flatMap_nil, List.append_nil] at perm
    by_cases exists_row : ∃ p ∈ C, p.1 = i
    · obtain ⟨p, hp, eq⟩ := exists_row
      have single : (C.filter fun q => q.1 = i) = {p} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨hp, eq⟩, fun q hq =>
            (hR.1 C hC).2 q (Finset.mem_filter.mp hq).1 p hp
              ((Finset.mem_filter.mp hq).2.trans eq.symm)⟩
      rw [single, Finset.toList_singleton, List.map_singleton] at perm ⊢
      exact List.perm_singleton.mp perm
    · have empty : (C.filter fun q => q.1 = i) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p hp eq => exists_row ⟨p, hp, eq⟩
      rw [empty, Finset.toList_empty, List.map_nil] at perm ⊢
      exact List.perm_nil.mp perm

private lemma overlap_parts {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R) :
    let parts := fun C : Column m => (B.map fun D => C ∩ D).filter fun E => decide E.Nonempty
    (∀ C ∈ R, ∀ D ∈ parts C, D.Nonempty ∧ D ⊆ C) ∧
      ∀ C ∈ R, ∀ p ∈ C, ((parts C).filter fun D => decide (p ∈ D)).length = 1 := by
  dsimp only
  constructor
  · intro C _ D h
    obtain ⟨member, nonempty⟩ := List.mem_filter.mp h
    obtain ⟨E, _, rfl⟩ := List.mem_map.mp member
    exact ⟨of_decide_eq_true nonempty, Finset.inter_subset_left⟩
  · intro C hC p hp
    have in_row : p.2 ∈ rowTrace p.1 R :=
      List.mem_flatMap.mpr ⟨C, hC, List.mem_map.mpr ⟨p, by simp [hp], rfl⟩⟩
    rw [hR.2, List.mem_range] at in_row
    rw [List.filter_filter, List.filter_map, List.length_map]
    convert (show (B.filter fun D => decide (p ∈ D)).length = 1 by
      rw [← trace_count B p.1 p.2, hB.2, List.count_range, ite_eq_left in_row]) using 2
    apply List.filter_congr
    intro D _
    by_cases h : p ∈ D
    · have nonempty : (C ∩ D).Nonempty := ⟨p, Finset.mem_inter.mpr ⟨hp, h⟩⟩
      simp [hp, h, nonempty]
    · simp [h]

private lemma pairs_mem {m : ℕ} (A : Alignment m) (p : Homology m) :
    p ∈ pairs A ↔ p.1.1 < p.2.1 ∧ ∃ C ∈ A, p.1 ∈ C ∧ p.2 ∈ C := by
  induction A with
  | nil => simp [pairs]
  | cons C A ih =>
    simp only [pairs, Finset.mem_union, columnPairs, Finset.mem_filter, Finset.mem_product, ih,
      List.mem_cons]
    grind

private lemma overlap_pairs {m : ℕ} (B R : Alignment m) :
    pairs (overlapAlignment B R) = pairs B ∩ pairs R := by
  ext p
  rw [Finset.mem_inter, pairs_mem, pairs_mem, pairs_mem]
  constructor
  · rintro ⟨lt, E, hE, h₁, h₂⟩
    obtain ⟨C, hC, he⟩ := List.mem_flatMap.mp hE
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    exact ⟨⟨lt, D, hD, (Finset.mem_inter.mp h₁).2, (Finset.mem_inter.mp h₂).2⟩,
      ⟨lt, C, hC, (Finset.mem_inter.mp h₁).1, (Finset.mem_inter.mp h₂).1⟩⟩
  · rintro ⟨⟨lt, D, hD, h₁, h₂⟩, _, C, hC, hc₁, hc₂⟩
    have hp := Finset.mem_inter.mpr ⟨hc₁, h₁⟩
    refine ⟨lt, C ∩ D, ?_, hp, Finset.mem_inter.mpr ⟨hc₂, h₂⟩⟩
    exact List.mem_flatMap.mpr ⟨C, hC, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨D, hD, rfl⟩, decide_eq_true ⟨p.1, hp⟩⟩⟩

theorem common_alignment {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R) :
    Valid lengths (overlapAlignment B R) ∧
      pairs (overlapAlignment B R) = pairs B ∩ pairs R := by
  obtain ⟨sub, one⟩ := overlap_parts lengths B R hB hR
  exact ⟨refinement_valid lengths R hR _ sub one, overlap_pairs B R⟩

theorem refinement_iff {m : ℕ} (lengths : Counts m) (R : Alignment m) (hR : Valid lengths R)
    (P : Finset (Homology m)) :
    (P ⊆ pairs R ∧ ∃ A : Alignment m, Valid lengths A ∧ pairs A = P) ↔
    ∃ parts : Column m → Alignment m,
      (∀ C ∈ R, ∀ D ∈ parts C, D.Nonempty ∧ D ⊆ C) ∧
      (∀ C ∈ R, ∀ p ∈ C, ((parts C).filter fun D => decide (p ∈ D)).length = 1) ∧
      pairs (R.flatMap parts) = P := by
  constructor
  · rintro ⟨hP, A, hA, rfl⟩
    obtain ⟨sub, one⟩ := overlap_parts lengths A R hA hR
    exact ⟨_, sub, one, (overlap_pairs A R).trans (Finset.inter_eq_left.mpr hP)⟩
  · rintro ⟨parts, sub, one, rfl⟩
    refine ⟨?_, _, refinement_valid lengths R hR parts sub one, rfl⟩
    intro p hp
    obtain ⟨lt, D, hD, h₁, h₂⟩ := (pairs_mem _ _).mp hp
    obtain ⟨C, hC, hd⟩ := List.mem_flatMap.mp hD
    have h := (sub C hC D hd).2
    exact (pairs_mem _ _).mpr ⟨lt, C, hC, h h₁, h h₂⟩

theorem attributionCorners {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R)
    (hM : (misses B R).Nonempty) :
    let M := (misses B R).card
    ∀ triple ∈ ([(M, 0, 0), (0, M, 0), (0, 0, M)] : List (ℕ × ℕ × ℕ)),
      ∃ S E : Alignment m, Valid lengths S ∧ Valid lengths E ∧
        pairs B ∩ pairs R ⊆ pairs E ∧ pairs E ⊆ pairs S ∧ pairs S ⊆ pairs R ∧
        attribution B R S E = triple := by
  obtain ⟨hH, eq⟩ := common_alignment lengths B R hB hR
  have incl : pairs B ∩ pairs R ⊆ pairs (overlapAlignment B R) := eq.ge
  have sub : pairs (overlapAlignment B R) ⊂ pairs R := by
    rw [eq]
    refine ⟨Finset.inter_subset_right, ?_⟩
    obtain ⟨p, hp⟩ := hM
    obtain ⟨mem, miss⟩ := Finset.mem_sdiff.mp hp
    exact fun h => miss (Finset.mem_inter.mp (h mem)).1
  have dj : Disjoint (misses B R) (pairs (overlapAlignment B R)) := by
    rw [eq]
    exact Finset.disjoint_sdiff.symm.mono_right Finset.inter_subset_left
  have h₁ := Finset.sdiff_eq_self_of_disjoint dj
  have h₂ := Finset.disjoint_iff_inter_eq_empty.mp dj
  have h₃ : misses B R ∩ pairs R = misses B R := Finset.inter_eq_left.mpr Finset.sdiff_subset
  have h₄ : misses B R \ pairs R = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.sdiff_subset
  intro M triple member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · refine ⟨_, _, hH, hH, incl, Finset.Subset.refl _, sub.1, ?_⟩
    simp [attribution, h₁, h₂, M]
  · refine ⟨_, _, hR, hH, incl, sub.1, Finset.Subset.refl _, ?_⟩
    simp [attribution, h₄, h₃, h₁, h₂, M]
  · refine ⟨_, _, hR, hR, Finset.inter_subset_right, Finset.Subset.refl _,
      Finset.Subset.refl _, ?_⟩
    simp [attribution, h₃, h₄, M]

end DecodingAttribution
