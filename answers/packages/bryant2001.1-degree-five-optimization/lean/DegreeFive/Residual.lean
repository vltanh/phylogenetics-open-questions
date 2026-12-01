module

public import DegreeFive.Hull

@[expose] public section
namespace DegreeFive
variable {α : Type*} [DecidableEq α]

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The eight-corner check: with all four first-two-coordinate cells present,
weak hierarchy leaves only a constant or a signed coordinate as the third bit. -/
theorem cube_classification : ∀ P : Finset Cube, CubeWeak P → CubeCross P →
    ∃ i : Fin 6, ∀ p ∈ P, p.2.2 = gate i p.1 p.2.1 := by
  unfold CubeWeak CubeCross
  decide

theorem side_mem {C : Finset (Finset α)} {R A : Finset α}
    (hA : ResidualSide C R A) (b : Bool) : side R A b ∈ C := by
  cases b <;> simp [side, hA.1, hA.2.2.2]

theorem mem_side_iff {R A : Finset α} {x : α} (hx : x ∈ R) (b : Bool) :
    x ∈ side R A b ↔ decide (x ∈ A) = b := by
  cases b <;> simp [side, hx]

theorem residual_cube_weak {C : Finset (Finset α)} (hW : WeakHierarchy C)
    {R A B D : Finset α} (hA : ResidualSide C R A)
    (hB : ResidualSide C R B) (hD : ResidualSide C R D) :
    CubeWeak (R.image (code A B D)) := by
  classical
  intro a b c hp
  obtain ⟨x, hxR, hx⟩ := Finset.mem_image.mp hp.1
  obtain ⟨y, hyR, hy⟩ := Finset.mem_image.mp hp.2.1
  obtain ⟨z, hzR, hz⟩ := Finset.mem_image.mp hp.2.2
  apply weak_forbids hW (side_mem hA a) (side_mem hB b) (side_mem hD c)
    (x := x) (y := y) (z := z)
  all_goals
    cases a <;> cases b <;> cases c <;> simp_all [side, code, Prod.mk.injEq]

theorem residual_cube_cross {C : Finset (Finset α)} {R A B D : Finset α}
    (hA : ResidualSide C R A) (hB : ResidualSide C R B)
    (hc : Cross R A B) : CubeCross (R.image (code A B D)) := by
  classical
  intro a b
  obtain ⟨x, hx⟩ := hc a b
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
  have hxR : x ∈ R := by
    cases a
    · exact (Finset.mem_sdiff.mp (by simpa [side] using hxA)).1
    · exact hA.2.2.1.1 (by simpa [side] using hxA)
  have hxa := (mem_side_iff hxR a).mp hxA
  have hxb := (mem_side_iff hxR b).mp hxB
  refine ⟨decide (x ∈ D), Finset.mem_image.mpr ⟨x, hxR, ?_⟩⟩
  simp [code, hxa, hxb]

/-- Three distinct residual bipartitions cannot coexist with a crossing pair. -/
theorem crossing_residual_classification {C : Finset (Finset α)}
    (hW : WeakHierarchy C) {R A B D : Finset α}
    (hA : ResidualSide C R A) (hB : ResidualSide C R B)
    (hD : ResidualSide C R D) (hc : Cross R A B) :
    D = A ∨ D = R \ A ∨ D = B ∨ D = R \ B := by
  classical
  obtain ⟨i, hi⟩ := cube_classification (R.image (code A B D))
    (residual_cube_weak hW hA hB hD) (residual_cube_cross hA hB hc)
  have hbits (x : α) (hx : x ∈ R) :
      decide (x ∈ D) = gate i (decide (x ∈ A)) (decide (x ∈ B)) :=
    hi (code A B D x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hDsub : D ⊆ R := hD.2.2.1.1
  fin_cases i
  · obtain ⟨x, hxD⟩ := hD.2.1
    have hb := hbits x (hDsub hxD)
    simp [gate, hxD] at hb
  · have hRD : R ⊆ D := by
      intro x hx
      have hb := hbits x hx
      simpa [gate] using hb
    exact False.elim (hD.2.2.1.2 hRD)
  · left
    apply Finset.ext
    intro x
    by_cases hxR : x ∈ R
    · have hb := hbits x hxR
      simpa [gate] using hb
    · have hxD : x ∉ D := fun h => hxR (hDsub h)
      have hxA : x ∉ A := fun h => hxR (hA.2.2.1.1 h)
      simp [hxD, hxA]
  · right; left
    apply Finset.ext
    intro x
    by_cases hxR : x ∈ R
    · have hb := hbits x hxR
      have hbool : decide (x ∈ D) = decide (x ∉ A) := by simpa [gate] using hb
      simpa [hxR] using (decide_eq_decide.mp hbool)
    · have hxD : x ∉ D := fun h => hxR (hDsub h)
      simp [hxD, hxR]
  · right; right; left
    apply Finset.ext
    intro x
    by_cases hxR : x ∈ R
    · have hb := hbits x hxR
      simpa [gate] using hb
    · have hxD : x ∉ D := fun h => hxR (hDsub h)
      have hxB : x ∉ B := fun h => hxR (hB.2.2.1.1 h)
      simp [hxD, hxB]
  · right; right; right
    apply Finset.ext
    intro x
    by_cases hxR : x ∈ R
    · have hb := hbits x hxR
      have hbool : decide (x ∈ D) = decide (x ∉ B) := by simpa [gate] using hb
      simpa [hxR] using (decide_eq_decide.mp hbool)
    · have hxD : x ∉ D := fun h => hxR (hDsub h)
      simp [hxD, hxR]

theorem noncross_laminar {R A B : Finset α} {a : α}
    (haR : a ∈ R) (haA : a ∉ A) (haB : a ∉ B)
    (hA : A ⊆ R) (hB : B ⊆ R) (hc : ¬ Cross R A B) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  classical
  unfold Cross at hc
  push_neg at hc
  obtain ⟨s, t, hst⟩ := hc
  have he : side R A s ∩ side R B t = ∅ :=
    hst
  cases s <;> cases t
  · have ha : a ∈ side R A false ∩ side R B false := by
      simp [side, haR, haA, haB]
    simpa [he] using ha
  · right; right
    intro x hxB
    by_contra hxA
    have hx : x ∈ side R A false ∩ side R B true := by
      simp [side, hB hxB, hxB, hxA]
    simpa [he] using hx
  · right; left
    intro x hxA
    by_contra hxB
    have hx : x ∈ side R A true ∩ side R B false := by
      simp [side, hA hxA, hxA, hxB]
    simpa [he] using hx
  · left
    exact Finset.disjoint_iff_inter_eq_empty.mpr (by simpa [side] using he)

theorem equal_size_disjoint {C : Finset (Finset α)} {R A B : Finset α} {a : α}
    (haR : a ∈ R) (hA : A ∈ residualSides C R a)
    (hB : B ∈ residualSides C R a) (hc : ¬ Cross R A B)
    (hne : A ≠ B) (hcard : A.card = B.card) : Disjoint A B := by
  classical
  obtain ⟨_, hA, haA⟩ := Finset.mem_filter.mp hA
  obtain ⟨_, hB, haB⟩ := Finset.mem_filter.mp hB
  rcases noncross_laminar haR haA haB hA.2.2.1.1 hB.2.2.1.1 hc with h | h | h
  · exact h
  · exact False.elim (hne (Finset.eq_of_subset_of_card_le h hcard.ge))
  · exact False.elim (hne (Finset.eq_of_subset_of_card_le h hcard.le).symm)

theorem no_three_disjoint_residuals {C : Finset (Finset α)} (hW : WeakHierarchy C)
    {R A B D : Finset α} (hA : ResidualSide C R A)
    (hB : ResidualSide C R B) (hD : ResidualSide C R D)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D) : False := by
  obtain ⟨x, hxA⟩ := hA.2.1
  obtain ⟨y, hyB⟩ := hB.2.1
  obtain ⟨z, hzD⟩ := hD.2.1
  have hxR := hA.2.2.1.1 hxA
  have hyR := hB.2.2.1.1 hyB
  have hzR := hD.2.2.1.1 hzD
  have hxB : x ∉ B := fun hx => Finset.disjoint_left.mp hAB hxA hx
  have hxD : x ∉ D := fun hx => Finset.disjoint_left.mp hAD hxA hx
  have hyA : y ∉ A := fun hy => Finset.disjoint_left.mp hAB hy hyB
  have hyD : y ∉ D := fun hy => Finset.disjoint_left.mp hBD hyB hy
  have hzA : z ∉ A := fun hz => Finset.disjoint_left.mp hAD hz hzD
  have hzB : z ∉ B := fun hz => Finset.disjoint_left.mp hBD hz hzD
  apply weak_forbids hW hA.2.2.2 hB.2.2.2 hD.2.2.2
    (x := z) (y := y) (z := x)
  all_goals simp_all

/-- Linear residual-list bound. The non-sharp constant two simplifies the
source-reviewed proof; it is sufficient for the degree-five running time. -/
theorem residual_count {C : Finset (Finset α)} (hW : WeakHierarchy C)
    {R : Finset α} {a : α} (haR : a ∈ R) :
    (residualSides C R a).card ≤ 2 * R.card := by
  classical
  let F := residualSides C R a
  by_cases hc : ∃ A ∈ F, ∃ B ∈ F, Cross R A B
  · obtain ⟨A, hAF, B, hBF, hcross⟩ := hc
    have ha : ResidualSide C R A ∧ a ∉ A := (Finset.mem_filter.mp hAF).2
    have hb : ResidualSide C R B ∧ a ∉ B := (Finset.mem_filter.mp hBF).2
    have hsub : F ⊆ {A, B} := by
      intro D hDF
      have hd : ResidualSide C R D ∧ a ∉ D := (Finset.mem_filter.mp hDF).2
      rcases crossing_residual_classification hW ha.1 hb.1 hd.1 hcross with h | h | h | h
      · simp [h]
      · have haa : a ∈ R \ A := by simp [haR, ha.2]
        exact False.elim (hd.2 (by simpa [h] using haa))
      · simp [h]
      · have hab : a ∈ R \ B := by simp [haR, hb.2]
        exact False.elim (hd.2 (by simpa [h] using hab))
    have hF : F.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨a, haR⟩
    change F.card ≤ 2 * R.card
    omega
  · have hnc : ∀ A ∈ F, ∀ B ∈ F, ¬ Cross R A B := by
      intro A hA B hB h
      exact hc ⟨A, hA, B, hB, h⟩
    have hfiber (j : ℕ) : (F.filter (fun A => A.card = j)).card ≤ 2 := by
      by_contra hn
      have hlt : 2 < (F.filter (fun A => A.card = j)).card := by omega
      obtain ⟨A, B, D, hA, hB, hD, hAB, hAD, hBD⟩ := Finset.two_lt_card_iff.mp hlt
      obtain ⟨hAF, hAj⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBF, hBj⟩ := Finset.mem_filter.mp hB
      obtain ⟨hDF, hDj⟩ := Finset.mem_filter.mp hD
      have da := equal_size_disjoint haR hAF hBF (hnc A hAF B hBF) hAB (hAj.trans hBj.symm)
      have db := equal_size_disjoint haR hAF hDF (hnc A hAF D hDF) hAD (hAj.trans hDj.symm)
      have dc := equal_size_disjoint haR hBF hDF (hnc B hBF D hDF) hBD (hBj.trans hDj.symm)
      exact no_three_disjoint_residuals hW
        (Finset.mem_filter.mp hAF).2.1 (Finset.mem_filter.mp hBF).2.1
        (Finset.mem_filter.mp hDF).2.1 da db dc
    have hmap : Set.MapsTo (fun A : Finset α => A.card) (F : Set (Finset α)) ((Finset.range R.card) : Set ℕ) := by
      intro A hAF
      have ha : ResidualSide C R A := (Finset.mem_filter.mp hAF).2.1
      exact Finset.mem_range.mpr (Finset.card_lt_card ha.2.2.1)
    calc
      (residualSides C R a).card = ∑ j ∈ Finset.range R.card, (F.filter (fun A => A.card = j)).card :=
        Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _j ∈ Finset.range R.card, 2 := Finset.sum_le_sum (fun j _ => hfiber j)
      _ = 2 * R.card := by simp [Nat.mul_comm]

theorem residual_entries_count {C : Finset (Finset α)} (hW : WeakHierarchy C)
    (R : Finset α) : (residualEntries C R).card ≤ 2 * R.card := by
  classical
  by_cases hR : R.Nonempty
  · simpa [residualEntries, hR] using residual_count hW (Classical.choose_spec hR)
  · simp [residualEntries, hR]

theorem residual_entry_orientation {C : Finset (Finset α)} {R A B : Finset α}
    (hA : A ∈ C) (hB : B ∈ C) (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hdis : Disjoint A B) (hunion : A ∪ B = R) :
    A ∈ residualEntries C R ∨ B ∈ residualEntries C R := by
  classical
  have hR : R.Nonempty := by rw [← hunion]; exact hneA.mono Finset.subset_union_left
  have hAR : A ⊆ R := by rw [← hunion]; exact Finset.subset_union_left
  have hBR : B ⊆ R := by rw [← hunion]; exact Finset.subset_union_right
  have hRA : R \ A = B := by
    ext x
    have hn : x ∈ B → x ∉ A := fun hxB hxA => Finset.disjoint_left.mp hdis hxA hxB
    rw [← hunion]
    simp only [Finset.mem_sdiff, Finset.mem_union]
    aesop
  have hRB : R \ B = A := by
    ext x
    have hn : x ∈ A → x ∉ B := fun hxA hxB => Finset.disjoint_left.mp hdis hxA hxB
    rw [← hunion]
    simp only [Finset.mem_sdiff, Finset.mem_union]
    aesop
  have hAss : A ⊂ R := by
    refine ⟨hAR, ?_⟩
    intro h
    obtain ⟨b, hb⟩ := hneB
    exact Finset.disjoint_left.mp hdis (h (hBR hb)) hb
  have hBss : B ⊂ R := by
    refine ⟨hBR, ?_⟩
    intro h
    obtain ⟨a, ha⟩ := hneA
    exact Finset.disjoint_left.mp hdis ha (h (hAR ha))
  let a := Classical.choose hR
  have haR : a ∈ R := Classical.choose_spec hR
  by_cases haA : a ∈ A
  · right
    have haB : a ∉ B := fun hb => Finset.disjoint_left.mp hdis haA hb
    simp only [residualEntries, dif_pos hR, residualSides, Finset.mem_filter]
    exact ⟨hB, ⟨hB, hneB, hBss, by simpa [hRB] using hA⟩, haB⟩
  · left
    simp only [residualEntries, dif_pos hR, residualSides, Finset.mem_filter]
    exact ⟨hA, ⟨hA, hneA, hAss, by simpa [hRA] using hB⟩, haA⟩

end DegreeFive
