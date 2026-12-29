import GusfieldAlleleParity.Defs

open GusfieldAlleleParity
open scoped BigOperators

namespace GusfieldAlleleParityChallenge

variable {n m : ℕ}

theorem anchor_bit_zero (g : Input n m) (qs : Skeleton g) (p : Column g qs) :
    columnBit g qs p (rootAllele g p.1) = false := by
  classical
  simp [columnBit]

private noncomputable def rowParity (g : Input n m) (qs : Skeleton g) (x : Phase n m)
    (p q : Column g qs) (i : Fin n) : Bool :=
  Bool.xor (Bool.xor (x i p.1) (x i q.1))
    (Bool.xor (rawBit g qs i false p) (rawBit g qs i false q))

private def rowGametes (a b : Bool → Bool) (s t : Bool) : Set (Bool × Bool) :=
  Set.range fun u : Bool => (a (Bool.xor u s), b (Bool.xor u t))

private theorem row_gametes (a b : Bool → Bool) (s t : Bool) :
    rowGametes a b s t =
      if a false ≠ a true ∧ b false ≠ b true then
        parityGametes (Bool.xor (Bool.xor s t) (Bool.xor (a false) (b false)))
      else rowGametes a b false false := by
  ext ⟨u, v⟩
  have ea : a = fun z => if z then a true else a false := by funext z; cases z <;> rfl
  have eb : b = fun z => if z then b true else b false := by funext z; cases z <;> rfl
  conv_lhs => rw [ea, eb]
  conv_rhs => rw [ea, eb]
  generalize a false = a0
  generalize a true = a1
  generalize b false = b0
  generalize b true = b1
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases s <;> cases t <;>
    cases u <;> cases v <;> simp [rowGametes, parityGametes]

private noncomputable def observedGametes (g : Input n m) (qs : Skeleton g) (x : Phase n m)
    (p q : Column g qs) : Set (Bool × Bool) :=
  Set.range fun l : Leaf n => (encodedBit g qs x p l, encodedBit g qs x q l)

private theorem observed_eq (g : Input n m) (qs : Skeleton g) (x : Phase n m)
    (p q : Column g qs) :
    observedGametes g qs x p q = forcedGametes g qs p q ∪
      {gh | ∃ i, DoubleHet g qs p q i ∧ gh ∈ parityGametes (rowParity g qs x p q i)} := by
  classical
  ext gh
  constructor
  · rintro ⟨(_ | ⟨i, u⟩), h⟩
    · exact Or.inl (Or.inl h.symm)
    · let a := fun u => rawBit g qs i u p
      let b := fun u => rawBit g qs i u q
      have hu : gh ∈ rowGametes a b (x i p.1) (x i q.1) := ⟨u, h⟩
      by_cases hd : DoubleHet g qs p q i
      · exact Or.inr ⟨i, hd, by
          have hh : a false ≠ a true ∧ b false ≠ b true := hd
          rwa [row_gametes, ite_eq_left hh] at hu⟩
      · refine Or.inl (Or.inr ⟨i, hd, ?_⟩)
        have hh : ¬ (a false ≠ a true ∧ b false ≠ b true) := hd
        rw [row_gametes, ite_eq_right hh] at hu
        obtain ⟨z, hz⟩ := hu
        exact ⟨z, by simpa [a, b] using hz.symm⟩
  · rintro (h | ⟨i, hd, h⟩)
    · rcases h with h | ⟨i, hd, u, h⟩
      · exact ⟨none, h.symm⟩
      · let a := fun u => rawBit g qs i u p
        let b := fun u => rawBit g qs i u q
        have hu : gh ∈ rowGametes a b false false := ⟨u, by simpa [a, b] using h.symm⟩
        have hv : gh ∈ rowGametes a b (x i p.1) (x i q.1) := by
          have hh : ¬ (a false ≠ a true ∧ b false ≠ b true) := hd
          rwa [row_gametes, ite_eq_right hh]
        obtain ⟨z, hz⟩ := hv
        exact ⟨some (i, z), hz⟩
    · let a := fun u => rawBit g qs i u p
      let b := fun u => rawBit g qs i u q
      have hu : gh ∈ rowGametes a b (x i p.1) (x i q.1) := by
        have hh : a false ≠ a true ∧ b false ≠ b true := hd
        rwa [row_gametes, ite_eq_left hh]
      obtain ⟨z, hz⟩ := hu
      exact ⟨some (i, z), hz⟩

private theorem parity_union (a b : Bool) (h : a ≠ b) :
    parityGametes a ∪ parityGametes b = Set.univ := by
  ext ⟨u, v⟩
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all [parityGametes]

private theorem xor_eq_xor_iff (a b c : Bool) :
    Bool.xor a b = c ↔ Bool.xor a c = b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem compatible_iff (g : Input n m) (qs : Skeleton g) (x : Phase n m) :
    Compatible g qs x ↔
      ∀ p q : Column g qs, p ≠ q → observedGametes g qs x p q ≠ Set.univ := by
  simp [Compatible, FourGametes, observedGametes, Set.eq_univ_iff_forall]

theorem fixed_splits_phase_equations (g : Input n m) (qs : Skeleton g) (x : Phase n m) :
    Compatible g qs x ↔ ∃ y, Equations g qs x y := by
  classical
  rw [compatible_iff]
  constructor
  · intro h
    let y (p q : Column g qs) :=
      if he : ∃ i, DoubleHet g qs p q i then rowParity g qs x p q he.choose else false
    refine ⟨y, fun p q hpq => ?_⟩
    have hnot : observedGametes g qs x p q ≠ Set.univ := h p q hpq
    rw [observed_eq] at hnot
    refine ⟨fun hf => hnot (by rw [hf, Set.univ_union]), fun he => ?_⟩
    have hy : y p q = rowParity g qs x p q he.choose := dite_eq_left he
    have hsub : parityGametes (y p q) ⊆
        {gh | ∃ i, DoubleHet g qs p q i ∧ gh ∈ parityGametes (rowParity g qs x p q i)} :=
      fun gh hg => ⟨he.choose, he.choose_spec, hy ▸ hg⟩
    refine ⟨fun hu => hnot (Set.eq_univ_of_univ_subset
      (hu ▸ Set.union_subset_union_right _ hsub)), fun i hi => ?_⟩
    rw [xor_eq_xor_iff]
    change rowParity g qs x p q i = y p q
    by_contra hne
    apply hnot
    apply Set.eq_univ_of_univ_subset
    rw [← parity_union _ _ hne]
    refine Set.union_subset ?_ ?_
    · exact fun gh hg => Or.inr ⟨i, hi, hg⟩
    · exact fun gh hg => Or.inr (hsub hg)
  · rintro ⟨y, h⟩ p q hpq
    obtain ⟨hf, hd⟩ := h p q hpq
    rw [observed_eq]
    by_cases he : ∃ i, DoubleHet g qs p q i
    · obtain ⟨hAvoid, hEq⟩ := hd he
      have hsub :
          {gh | ∃ i, DoubleHet g qs p q i ∧ gh ∈ parityGametes (rowParity g qs x p q i)} ⊆
            parityGametes (y p q) := by
        rintro gh ⟨i, hi, hg⟩
        have hr : rowParity g qs x p q i = y p q := (xor_eq_xor_iff _ _ _).mp (hEq i hi)
        rwa [hr] at hg
      intro hu
      exact hAvoid (Set.eq_univ_of_univ_subset (hu ▸ Set.union_subset_union_right _ hsub))
    · have he' : {gh | ∃ i, DoubleHet g qs p q i ∧
          gh ∈ parityGametes (rowParity g qs x p q i)} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨i, hi, _⟩ => he ⟨i, hi⟩)
      rwa [he', Set.union_empty]

/-- A phase choice preserves the unordered pair supplied by the input. -/
theorem phased_pair (g : Input n m) (x : Phase n m) (i : Fin n) (c : Fin m) :
    let pair := (phasedAllele g x c (some (i, false)), phasedAllele g x c (some (i, true)))
    pair = g.genotype i c ∨ pair = (g.genotype i c).swap := by
  cases h : x i c <;> simp [phasedAllele, chooseAllele, h, Prod.swap]

/-- The shared phase switch cancels for columns of the same locus. -/
theorem same_locus_parity (g : Input n m) (qs : Skeleton g) (x : Phase n m)
    (y : Column g qs → Column g qs → Bool) (h : Equations g qs x y)
    (p q : Column g qs) (hpq : p ≠ q) (hsite : p.1 = q.1) (i : Fin n)
    (hi : DoubleHet g qs p q i) :
    y p q = Bool.xor (rawBit g qs i false p) (rawBit g qs i false q) := by
  simpa [hsite] using ((h p q hpq).2 ⟨i, hi⟩).2 i hi

/-- An anchor at zero makes compatible split supports disjoint or nested. -/
theorem compatible_laminar (g : Input n m) (qs : Skeleton g) (x : Phase n m) :
    Compatible g qs x ↔ ∀ p q : Column g qs, p ≠ q →
      Disjoint (oneSupport g qs x p) (oneSupport g qs x q) ∨
      oneSupport g qs x p ⊆ oneSupport g qs x q ∨
      oneSupport g qs x q ⊆ oneSupport g qs x p := by
  classical
  constructor
  · intro h p q hpq
    by_contra! hBad
    obtain ⟨ab, habA, habB⟩ := Set.not_disjoint_iff.mp hBad.1
    obtain ⟨a, haA, haB⟩ := Set.not_subset.mp hBad.2.1
    obtain ⟨b, hbB, hbA⟩ := Set.not_subset.mp hBad.2.2
    have haB' : encodedBit g qs x q a = false := Bool.eq_false_of_not_eq_true haB
    have hbA' : encodedBit g qs x p b = false := Bool.eq_false_of_not_eq_true hbA
    apply h p q hpq
    rintro ⟨u, v⟩
    cases u <;> cases v
    · exact ⟨none, rfl⟩
    · exact ⟨b, Prod.ext hbA' hbB⟩
    · exact ⟨a, Prod.ext haA haB'⟩
    · exact ⟨ab, Prod.ext habA habB⟩
  · intro h p q hpq hFour
    rcases h p q hpq with hDisjoint | hSub | hSub
    · obtain ⟨l, hl⟩ := hFour (true, true)
      exact Set.disjoint_left.mp hDisjoint (congrArg Prod.fst hl) (congrArg Prod.snd hl)
    · obtain ⟨l, hl⟩ := hFour (true, false)
      have hB : encodedBit g qs x q l = true := hSub (congrArg Prod.fst hl)
      simp [hB] at hl
    · obtain ⟨l, hl⟩ := hFour (false, true)
      have hA : encodedBit g qs x p l = true := hSub (congrArg Prod.snd hl)
      simp [hA] at hl

theorem choice_bound (g : Input n m) :
    pruferChoiceCount g ≤ (excess g + 2) ^ (excess g) := by
  classical
  unfold pruferChoiceCount
  calc
    _ ≤ ∏ c : Fin m, (excess g + 2) ^ (alleleCount g c - 2) := by
      apply Finset.prod_le_prod
      intro c _
      by_cases hc : alleleCount g c ≤ 2
      · simp [Nat.sub_eq_zero_of_le hc]
      · have hsingle : alleleCount g c - 2 ≤ excess g :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (alleleCount g i - 2))
            (Finset.mem_univ c)
        gcongr
        omega
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; rfl

end GusfieldAlleleParityChallenge
