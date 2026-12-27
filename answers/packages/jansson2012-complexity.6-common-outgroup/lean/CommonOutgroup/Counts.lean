import CommonOutgroup.Build

namespace CommonOutgroup

variable {s : ℕ}

noncomputable def denseInputEquiv :
    (Bool × DistinctPairs (Fin s)) ≃
      {p : TwoBlocks s × TwoBlocks s // (denseGraph s).Adj p.1 p.2} where
  toFun p := ⟨((p.1, p.2.1.1), (p.1, p.2.1.2)), rfl, p.2.2⟩
  invFun p := (p.1.1.1, ⟨(p.1.1.2, p.1.2.2), p.2.2⟩)
  left_inv := by rintro ⟨b, ⟨⟨i, j⟩, h⟩⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨b, i⟩, ⟨c, j⟩⟩, h⟩
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext h.1 rfl)

theorem dense_input_size : inputSize (denseGraph s) = denseInput s := by
  classical
  have h := (Fintype.card_congr (denseInputEquiv (s := s))).symm
  have ho : orientedInputSize (denseGraph s) = 2 * (s * (s - 1)) := by
    unfold orientedInputSize
    rw [h, Fintype.card_prod, Fintype.card_bool, distinctPairs_card, Fintype.card_fin]
  simp [inputSize, ho, denseInput]

theorem nonzero_fin_card (hs : 1 ≤ s) :
    Fintype.card {i : Fin s // i.val ≠ 0} = s - 1 := by
  classical
  let e : {i : Fin s // i.val = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⟨0, by omega⟩, rfl⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact Fin.ext i.2.symm
      right_inv := by intro u; cases u; rfl }
  have hz := Fintype.card_congr e
  simpa only [Fintype.card_fin, hz, Fintype.card_unit] using
    (Fintype.card_subtype_compl (fun i : Fin s => i.val = 0))

noncomputable def sparseInputEquiv (hs : 1 ≤ s) :
    (Bool × {i : Fin s // i.val ≠ 0} × Bool) ≃
      {p : TwoBlocks s × TwoBlocks s // (sparseGraph s).Adj p.1 p.2} := by
  classical
  let zero : Fin s := ⟨0, by omega⟩
  let encode : Bool × {i : Fin s // i.val ≠ 0} × Bool →
      {p : TwoBlocks s × TwoBlocks s // (sparseGraph s).Adj p.1 p.2} := fun p =>
    if p.2.2 then
      ⟨((p.1, p.2.1.1), (p.1, zero)), rfl,
        (fun h => p.2.1.2 (congrArg Fin.val h)), Or.inr rfl⟩
    else
      ⟨((p.1, zero), (p.1, p.2.1.1)), rfl,
        (fun h => p.2.1.2 (congrArg Fin.val h.symm)), Or.inl rfl⟩
  let decode : {p : TwoBlocks s × TwoBlocks s // (sparseGraph s).Adj p.1 p.2} →
      Bool × {i : Fin s // i.val ≠ 0} × Bool := fun p =>
    if h : p.1.1.2.val = 0 then
      (p.1.1.1, ⟨p.1.2.2, by
        intro hy
        exact p.2.2.1 (Fin.ext (h.trans hy.symm))⟩, false)
    else (p.1.1.1, ⟨p.1.1.2, h⟩, true)
  refine ⟨encode, decode, ?_, ?_⟩
  · rintro ⟨b, ⟨i, hi⟩, d⟩
    cases d <;> simp [encode, decode, zero, hi]
  · rintro ⟨⟨⟨b, i⟩, ⟨c, j⟩⟩, h⟩
    have hbc := h.1
    change b = c at hbc
    subst c
    apply Subtype.ext
    by_cases hi : i.val = 0
    · have hi0 : i = zero := Fin.ext hi
      subst i
      simp [encode, decode, zero]
    · have hj : j.val = 0 := h.2.2.resolve_left hi
      have hj0 : j = zero := Fin.ext hj
      subst j
      simp [encode, decode, zero, hi]

theorem sparse_input_size (hs : 2 ≤ s) :
    inputSize (sparseGraph s) = sparseInput s := by
  classical
  have h := (Fintype.card_congr (sparseInputEquiv (s := s) (by omega))).symm
  have ho : orientedInputSize (sparseGraph s) = 2 * (2 * (s - 1)) := by
    have hs' : 1 ≤ s := by omega
    unfold orientedInputSize
    rw [h, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, nonzero_fin_card hs']
    ring
  simp [inputSize, ho, sparseInput]

theorem dense_extra_scores (hs : 2 ≤ s) :
    extraScore (denseGraph s) (canonical (V := TwoBlocks s)) = s * s ∧
    extraScore (denseGraph s) (buildHierarchy (denseGraph s)) = s * s * (s - 1) := by
  rw [extraScore, extraScore, two_block_optimum_score, (dense_build_score hs).2.2,
    dense_input_size]
  unfold optimumTotal denseTotal denseInput
  have hopt : s * (2 * s - 1) = s * s + s * (s - 1) := by
    have heq : 2 * s - 1 = (s - 1) + s := by omega
    rw [heq]
    ring
  have hbuild : s * (s - 1) * (s + 1) = s * s * (s - 1) + s * (s - 1) := by ring
  constructor <;> omega

theorem dense_extra_ratio (hs : 2 ≤ s) :
    extraScore (denseGraph s) (buildHierarchy (denseGraph s)) =
      (s - 1) * extraScore (denseGraph s) (canonical (V := TwoBlocks s)) := by
  rw [(dense_extra_scores hs).1, (dense_extra_scores hs).2]
  ring

theorem total_ratio_identity (hs : 2 ≤ s) :
    (denseTotal s : ℚ) / optimumTotal s =
      ((2 * s + 1 : ℕ) : ℚ) / 4 - 3 / (4 * ((2 * s - 1 : ℕ) : ℚ)) := by
  have hs1 : s - 1 + 1 = s := by omega
  have hs2 : 2 * s - 1 + 1 = 2 * s := by omega
  have hspos : (0 : ℚ) < s := by exact_mod_cast (show 0 < s by omega)
  have htpos : (0 : ℚ) < (2 * s - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * s - 1 by omega)
  have hc1 : ((s - 1 : ℕ) : ℚ) = s - 1 := Nat.cast_sub (by omega : 1 ≤ s)
  have hc2 : ((2 * s - 1 : ℕ) : ℚ) = 2 * s - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s)]
    norm_cast
  simp only [denseTotal, optimumTotal, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    hc1, hc2, Nat.cast_ofNat]
  have hz : (2 * (s : ℚ) - 1) ≠ 0 := by rw [← hc2]; exact ne_of_gt htpos
  have hz' : -1 + (s : ℚ) * 2 ≠ 0 := by
    intro h
    apply hz
    linarith
  field_simp [ne_of_gt hspos, hz, hz'] <;> try ring
  all_goals field_simp [hz'] <;> ring

/-- Integer factors already witness the absence of any uniform constant factor. -/
theorem dense_extra_unbounded (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧
      0 < extraScore (denseGraph s) (canonical (V := TwoBlocks s)) ∧
      k * extraScore (denseGraph s) (canonical (V := TwoBlocks s)) <
        extraScore (denseGraph s) (buildHierarchy (denseGraph s)) := by
  refine ⟨k + 2, by omega, ?_, ?_⟩
  · rw [(dense_extra_scores (s := k + 2) (by omega)).1]
    positivity
  · rw [(dense_extra_scores (s := k + 2) (by omega)).1,
      (dense_extra_scores (s := k + 2) (by omega)).2]
    have heq : k + 2 - 1 = k + 1 := by omega
    rw [heq]
    nlinarith

end CommonOutgroup
