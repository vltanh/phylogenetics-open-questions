module

public import CollapsePrior.Model

@[expose] public section

open scoped BigOperators ENNReal

namespace CollapsePrior

variable {n : ℕ} {P : Partition n}

private def SameBlock (P : Partition n) (a b : Fin n) : Prop :=
  ∃ B ∈ P, a ∈ B ∧ b ∈ B

private theorem sameBlock_refl (hP : IsPartition P) (a : Fin n) : SameBlock P a a := by
  obtain ⟨B, ⟨hB, ha⟩, _⟩ := hP.2 a
  exact ⟨B, hB, ha, ha⟩

private theorem sameBlock_symm {a b : Fin n} (hab : SameBlock P a b) : SameBlock P b a := by
  obtain ⟨B, hB, ha, hb⟩ := hab
  exact ⟨B, hB, hb, ha⟩

private theorem block_unique (hP : IsPartition P) {B D : Finset (Fin n)} {a : Fin n}
    (hB : B ∈ P) (hD : D ∈ P) (ha : a ∈ B) (ha' : a ∈ D) : B = D :=
  (hP.2 a).unique ⟨hB, ha⟩ ⟨hD, ha'⟩

private theorem sameBlock_trans (hP : IsPartition P) {a b c : Fin n}
    (hab : SameBlock P a b) (hbc : SameBlock P b c) : SameBlock P a c := by
  obtain ⟨B, hB, ha, hb⟩ := hab
  obtain ⟨D, hD, hb', hc⟩ := hbc
  exact ⟨B, hB, ha, block_unique hP hD hB hb' hb ▸ hc⟩

private def leftPosition (j : Gap n) : Fin n :=
  ⟨j.val, by have := j.isLt; omega⟩

private def rightPosition (j : Gap n) : Fin n :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

private theorem adjacent (s : Equiv.Perm (Fin n)) (cut : Cut n) (j : Gap n) :
    ShareRun s cut (s (leftPosition j)) (s (rightPosition j)) ↔ cut j = false := by
  simp only [ShareRun, Equiv.symm_apply_apply, leftPosition, rightPosition, Nat.min_eq_left
    (Nat.le_succ _), Nat.max_eq_right (Nat.le_succ _)]
  constructor
  · intro h
    exact h j le_rfl (Nat.lt_succ_self _)
  · intro h i hji hij
    have hi : i = j := Fin.ext (by omega)
    simpa only [hi] using h

theorem realizes_cut_unique (s : Equiv.Perm (Fin n)) {cut₁ cut₂ : Cut n}
    (h₁ : Realizes s cut₁ P) (h₂ : Realizes s cut₂ P) : cut₁ = cut₂ := by
  funext j
  have h : cut₁ j = false ↔ cut₂ j = false :=
    (adjacent s cut₁ j).symm.trans
      ((h₁ _ _).trans ((h₂ _ _).symm.trans (adjacent s cut₂ j)))
  cases h₁j : cut₁ j <;> cases h₂j : cut₂ j <;> simp_all

private noncomputable def boundaryCut (s : Equiv.Perm (Fin n)) (P : Partition n) : Cut n := by
  classical
  exact fun j => decide (¬ SameBlock P (s (leftPosition j)) (s (rightPosition j)))

private theorem boundaryCut_false (s : Equiv.Perm (Fin n)) (P : Partition n) (j : Gap n) :
    boundaryCut s P j = false ↔ SameBlock P (s (leftPosition j)) (s (rightPosition j)) := by
  classical
  simp [boundaryCut]

private theorem interval_sameBlock (hP : IsPartition P) (s : Equiv.Perm (Fin n))
    (u v : Fin n) (huv : u.val ≤ v.val)
    (hh : ∀ j : Gap n, u.val ≤ j.val → j.val < v.val →
      SameBlock P (s (leftPosition j)) (s (rightPosition j))) : SameBlock P (s u) (s v) := by
  have worker (m : ℕ) :
      ∀ w : Fin n, w.val = m → u.val ≤ w.val → w.val ≤ v.val →
        SameBlock P (s u) (s w) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hm huw hwv
      by_cases he : u.val = w.val
      · have he' := Fin.ext he
        rw [← he']
        exact sameBlock_refl hP _
      · have hw := w.isLt
        let j : Gap n := ⟨w.val - 1, by omega⟩
        have hj : j.val = w.val - 1 := rfl
        have hright : rightPosition j = w := Fin.ext (by simp only [rightPosition, hj]; omega)
        have hstep := hh j (by omega) (by omega)
        have hleft : (leftPosition j).val = j.val := rfl
        rw [hright] at hstep
        exact sameBlock_trans hP (ih j.val (by omega) (leftPosition j) hleft
          (by omega) (by omega)) hstep
  exact worker v.val v rfl huv le_rfl

/-- A compatible order determines a unique gap cut at the block boundaries. -/
theorem unique_cut_pattern (hP : IsPartition P) (s : Equiv.Perm (Fin n)) :
    (∃! cut : Cut n, Realizes s cut P) ↔ Contiguous s P := by
  constructor
  · rintro ⟨cut, hc, _⟩ B hB a b i ha hb hlo hhi
    have hpair := (hc a b).2 ⟨B, hB, ha, hb⟩
    have hrun : ShareRun s cut a (s i) := by
      intro j hj hj'
      simp only [Equiv.symm_apply_apply] at hj hj'
      exact hpair j (by omega) (by omega)
    obtain ⟨D, hD, ha', hi⟩ := (hc a (s i)).1 hrun
    exact block_unique hP hD hB ha' ha ▸ hi
  · intro hs
    have hr : Realizes s (boundaryCut s P) P := by
      intro a b
      change ShareRun s (boundaryCut s P) a b ↔ SameBlock P a b
      constructor
      · intro h
        by_cases hab : (s.symm a).val ≤ (s.symm b).val
        · simpa only [Equiv.apply_symm_apply] using
            interval_sameBlock hP s (s.symm a) (s.symm b) hab (fun j hj hj' =>
              (boundaryCut_false s P j).1 (h j
                (by simpa only [min_eq_left hab] using hj)
                (by simpa only [max_eq_right hab] using hj')))
        · have hba : (s.symm b).val ≤ (s.symm a).val := by omega
          simpa only [Equiv.apply_symm_apply] using
            sameBlock_symm (interval_sameBlock hP s (s.symm b) (s.symm a) hba (fun j hj hj' =>
              (boundaryCut_false s P j).1 (h j
                (by simpa only [min_eq_right hba] using hj)
                (by simpa only [max_eq_left hba] using hj'))))
      · rintro ⟨B, hB, ha, hb⟩ j hj hj'
        apply (boundaryCut_false s P j).2
        exact ⟨B, hB, hs B hB a b (leftPosition j) ha hb hj (by dsimp [leftPosition]; omega),
          hs B hB a b (rightPosition j) ha hb (by dsimp [rightPosition]; omega)
            (by dsimp [rightPosition]; omega)⟩
    exact ⟨boundaryCut s P, hr, fun _ hc => realizes_cut_unique s hc hr⟩

private theorem cuts_card (hn : 1 ≤ n) (hP : IsPartition P) (s : Equiv.Perm (Fin n))
    (hs : Contiguous s P) (cut : Cut n) (hc : Realizes s cut P) :
    ({j ∈ Finset.univ | cut j = true} : Finset (Gap n)).card + 1 = P.card := by
  classical
  let first (B : ↥P) : Fin n :=
    (B.val.image s.symm).min' ((hP.1 B B.property).image s.symm)
  let zero : Fin n := ⟨0, by omega⟩
  let gaps := ({j ∈ Finset.univ | cut j = true} : Finset (Gap n))
  have hmem (B : ↥P) : s (first B) ∈ B.val := by
    obtain ⟨a, ha, hfirst⟩ := Finset.mem_image.mp
      (Finset.min'_mem (B.val.image s.symm) ((hP.1 B B.property).image s.symm))
    change s.symm a = first B at hfirst
    rw [← hfirst, Equiv.apply_symm_apply]
    exact ha
  have hmin (B : ↥P) (i : Fin n) (hi : s i ∈ B.val) : first B ≤ i :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s i, hi, s.symm_apply_apply i⟩)
  have hfirst : Function.Injective first := by
    intro B D h
    apply Subtype.ext
    exact block_unique hP B.property D.property (hmem B) (h.symm ▸ hmem D)
  have hr : Function.Injective (@rightPosition n) := by
    intro j k h
    have hh := congrArg Fin.val h
    exact Fin.ext (by dsimp [rightPosition] at hh; omega)
  have hneq : zero ∉ gaps.image rightPosition := by
    intro h
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp h
    have hh := congrArg Fin.val h
    dsimp [rightPosition, zero] at hh
    omega
  have himage : (Finset.univ.image first) = insert zero (gaps.image rightPosition) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨B, rfl⟩
      by_cases hzero : first B = zero
      · exact Or.inl hzero
      · right
        have hnzero : (first B).val ≠ 0 := fun h => hzero (Fin.ext h)
        have hb := (first B).isLt
        let j : Gap n := ⟨(first B).val - 1, by omega⟩
        have hjel : rightPosition j = first B := Fin.ext (by
          dsimp [rightPosition, j]
          omega)
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjel⟩
        by_contra hcut
        have hfalse : cut j = false := Bool.eq_false_of_not_eq_true hcut
        obtain ⟨D, hD, hl, hr⟩ := (hc _ _).1 ((adjacent s cut j).2 hfalse)
        rw [hjel] at hr
        have he := block_unique hP hD B.property hr (hmem B)
        have hm := hmin B (leftPosition j) (he ▸ hl)
        have hval : (first B).val ≤ (leftPosition j).val := hm
        dsimp [leftPosition, j] at hval
        omega
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · obtain ⟨B, ⟨hB, hz⟩, _⟩ := hP.2 (s zero)
        have h : (first ⟨B, hB⟩).val ≤ zero.val := hmin ⟨B, hB⟩ zero hz
        exact ⟨⟨B, hB⟩, Fin.ext (by dsimp [zero] at *; omega)⟩
      · obtain ⟨B, ⟨hB, hb⟩, _⟩ := hP.2 (s (rightPosition j))
        let B' : ↥P := ⟨B, hB⟩
        refine ⟨B', ?_⟩
        have hle : (first B').val ≤ (rightPosition j).val := hmin B' (rightPosition j) hb
        by_contra hne
        have hlt : (first B').val < (rightPosition j).val :=
          lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
        have hl : s (leftPosition j) ∈ B := by
          apply hs B hB (s (first B')) (s (rightPosition j)) (leftPosition j) (hmem B') hb
          · simp only [Equiv.symm_apply_apply, min_eq_left hle]
            dsimp [leftPosition, rightPosition] at *
            omega
          · simp only [Equiv.symm_apply_apply, max_eq_right hle]
            exact Nat.le_succ _
        have hf := (adjacent s cut j).1 ((hc _ _).2 ⟨B, hB, hl, hb⟩)
        have ht : cut j = true := (Finset.mem_filter.mp hj).2
        rw [ht] at hf
        contradiction
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ hfirst, Finset.card_insert_of_notMem hneq,
    Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_coe] at hcard
  exact hcard.symm

/-- Each compatible order assigns the same probability to the specified partition. -/
theorem compatible_order_mass (hn : 1 ≤ n) (hP : IsPartition P)
    (s : Equiv.Perm (Fin n)) (hs : Contiguous s P)
    (q : ℝ≥0∞) (_hq : 0 < q) (_hq1 : q < 1) :
    OrderPartitionMass q s P = q ^ (n - P.card) * (1 - q) ^ (P.card - 1) := by
  classical
  obtain ⟨cut, hc, hunique⟩ := (unique_cut_pattern hP s).2 hs
  have htrue : ({j ∈ Finset.univ | cut j = true} : Finset (Gap n)).card = P.card - 1 := by
    have h := cuts_card hn hP s hs cut hc
    omega
  have hfalse : ({j ∈ Finset.univ | ¬cut j = true} : Finset (Gap n)).card = n - P.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Gap n))) (fun j => cut j = true)
    rw [htrue, Finset.card_univ, Fintype.card_fin] at h
    have hc := cuts_card hn hP s hs cut hc
    omega
  have hmass : OrderPartitionMass q s P = CutMass q cut := by
    unfold OrderPartitionMass
    rw [Finset.sum_eq_single cut, ite_eq_left hc]
    · intro c _ hne
      exact ite_eq_right (fun h => hne (hunique c h))
    · simp
  rw [hmass, CutMass, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    htrue, hfalse, mul_comm]

end CollapsePrior
