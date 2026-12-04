module

public import SackinOrbits.Results

public noncomputable section
namespace SackinOrbits

private theorem first_mismatch {h : ℕ} {x y : Word h} (ne : x ≠ y) :
    ∃ m : Fin h, x m ≠ y m ∧ (∀ i < m, x i = y i) ∧ prefixLength x y = m.val := by
  classical
  let differences := Finset.univ.filter (fun i : Fin h => x i ≠ y i)
  obtain ⟨i, hi⟩ := not_forall.mp (fun he => ne (funext he))
  have hn : differences.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m := differences.min' hn
  have hm := (Finset.mem_filter.mp (Finset.min'_mem differences hn)).2
  have ha : ∀ i < m, x i = y i := by
    intro i hi
    by_contra hne
    have hi' : i ∈ differences := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact (not_le_of_gt hi) (Finset.min'_le differences i hi')
  refine ⟨m, hm, ha, ?_⟩
  have heq : (Finset.univ.filter (fun t : Fin h => ∀ i : Fin h, i ≤ t → x i = y i)) =
      Finset.Iio m := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun he => lt_of_not_ge (fun hle => hm (he m hle)),
           fun ht i hi => ha i (lt_of_le_of_lt hi ht)⟩
  unfold prefixLength
  rw [heq, Fin.card_Iio]

private theorem mismatch_length {h : ℕ} {x y : Word h} (m : Fin h)
    (hm : x m ≠ y m) (ha : ∀ i < m, x i = y i) : prefixLength x y = m.val := by
  obtain ⟨v, hv, hb, he⟩ := first_mismatch (fun hh => hm (congrFun hh m))
  have eq : v = m := le_antisymm
    (le_of_not_gt (fun hl => hm (hb m hl)))
    (le_of_not_gt (fun hl => hv (ha v hl)))
  exact he.trans (congrArg Fin.val eq)

private theorem pair_branching {h : ℕ} {x y z : Word h} (xy : x ≠ y)
    (xz : x ≠ z) (yz : y ≠ z) (order : prefixLength x y ≤ prefixLength x z) :
    binaryTriple (prefixLength x y) (prefixLength x z) (prefixLength y z) := by
  obtain ⟨a, hane, hap, ha⟩ := first_mismatch xy
  obtain ⟨b, hbne, hbp, hb⟩ := first_mismatch xz
  rw [ha, hb] at order ⊢
  have hab : a ≤ b := order
  rcases lt_or_eq_of_le hab with hab | rfl
  · have hm : y a ≠ z a := by
      rw [← hbp a hab]
      exact Ne.symm hane
    have hp : ∀ i < a, y i = z i := fun i hi => (hap i hi).symm.trans (hbp i (hi.trans hab))
    rw [mismatch_length a hm hp]
    exact Or.inr (Or.inl ⟨rfl, hab⟩)
  · obtain ⟨c, hcne, _, hc⟩ := first_mismatch yz
    rw [hc]
    have hle : a < c := by
      by_contra hn
      rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | he
      · exact hcne ((hap c hlt).symm.trans (hbp c hlt))
      · subst c
        exact hcne (by cases hx : x a <;> cases hy : y a <;> cases hz : z a <;> simp_all)
    exact Or.inl ⟨rfl, hle⟩

/-- On any three distinct actual leaf words, exactly two pairs meet first. -/
theorem word_branching_triple {h : ℕ} {x y z : Word h}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    binaryTriple (prefixLength x y) (prefixLength x z) (prefixLength y z) := by
  have symm : prefixLength z y = prefixLength y z := by
    unfold prefixLength
    congr 1
    ext t
    simp [eq_comm]
  rcases le_total (prefixLength x y) (prefixLength x z) with order | order
  · exact pair_branching xy xz yz order
  · have h := pair_branching xz xy yz.symm order
    rw [symm] at h
    unfold binaryTriple at h ⊢
    rcases h with ⟨hab,hlt⟩ | ⟨hac,hlt⟩ | ⟨hbc,hlt⟩
    · exact Or.inl ⟨hab.symm, hab ▸ hlt⟩
    · exact Or.inr (Or.inr ⟨hac,hlt⟩)
    · exact Or.inr (Or.inl ⟨hbc,hlt⟩)

/-- Recover a binomial coefficient by finite differences once its
binomial expansion is known. -/
theorem newton_difference (j r : ℕ) (hj : 0 < j) (hr : r < j)
    (expansion : ∀ h, orbitCount h j = closed h j) :
    (coefficient j r : ℤ) = ∑ i ∈ Finset.range (r+1),
      (-1 : ℤ)^(r-i) * (Nat.choose r i : ℤ) * (orbitCount i j : ℤ) := by
  let f : ℕ → ℤ := fun h => orbitCount h j
  have hf : f = ∑ e ∈ Finset.range j, (coefficient j e : ℤ) •
      (fun h : ℕ => (h.choose e : ℤ)) := by
    ext h
    simp [f, expansion, closed, Nat.ne_of_gt hj, Finset.sum_apply]
  have hterm (e : ℕ) :
      Nat.iterate (fwdDiff (1 : ℕ)) r ((coefficient j e : ℤ) •
        (fun h : ℕ => (h.choose e : ℤ))) 0 =
      if r = e then (coefficient j e : ℤ) else 0 := by
    rw [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero]
    split <;> simp
  calc
    _ = Nat.iterate (fwdDiff (1 : ℕ)) r f 0 := by
      rw [hf, fwdDiff_iter_finsetSum, Finset.sum_apply]
      simp_rw [hterm]
      symm
      rw [Finset.sum_eq_single r]
      · simp
      · intro e _ he
        simp [Ne.symm he]
      · simp [hr]
    _ = _ := by simpa [f, zsmul_eq_mul] using fwdDiff_iter_eq_sum_shift (1 : ℕ) f r 0

end SackinOrbits
