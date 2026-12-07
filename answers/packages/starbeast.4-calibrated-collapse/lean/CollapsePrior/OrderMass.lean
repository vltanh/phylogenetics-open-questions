module

public import CollapsePrior.Cuts

@[expose] public section

open scoped BigOperators ENNReal

namespace CollapsePrior

variable {n : ℕ} {P : Partition n}

private noncomputable def owner (hP : IsPartition P) (a : Fin n) : ↥P :=
  ⟨(hP.2 a).choose, (hP.2 a).choose_spec.1.1⟩

private theorem owns (hP : IsPartition P) {a : Fin n} {B : Finset (Fin n)} (hB : B ∈ P) :
    a ∈ B ↔ owner hP a = ⟨B, hB⟩ := by
  have ht : a ∈ (owner hP a).val := (hP.2 a).choose_spec.1.2
  exact ⟨fun ha => Subtype.ext ((hP.2 a).unique ⟨(owner hP a).property, ht⟩ ⟨hB, ha⟩),
    fun h => by rwa [h] at ht⟩

/-- Sorting labels by their block, then by their label, gives a compatible order. -/
theorem exists_compatible_order (hP : IsPartition P) : ∃ s : Equiv.Perm (Fin n), Contiguous s P := by
  classical
  let g (a : Fin n) : Lex (Fin P.card × Fin n) := toLex (P.equivFin (owner hP a), a)
  have hg : Function.Injective g := fun a b h => congrArg (fun x => (ofLex x).2) h
  let e := Equiv.ofInjective g hg
  let : Fintype (Set.range g) := Fintype.ofFinite _
  let r := Fintype.orderIsoFinOfCardEq (Set.range g)
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
  let s : Equiv.Perm (Fin n) := r.toEquiv.trans e.symm
  have he (i : Fin n) : g (s i) = (r i).val := by
    change (e (e.symm (r i))).val = _
    rw [Equiv.apply_symm_apply]
  have hmon : Monotone (g ∘ s) := by
    intro i j hij
    change g (s i) ≤ g (s j)
    rw [he, he]
    exact r.monotone hij
  have howner {a b : Fin n} (hab : g a ≤ g b) :
      P.equivFin (owner hP a) ≤ P.equivFin (owner hP b) :=
    Prod.Lex.monotone_fst _ _ hab
  refine ⟨s, ?_⟩
  intro B hB a b j ha hb hj hj'
  have hoa := (owns hP hB).1 ha
  have hob := (owns hP hB).1 hb
  apply (owns hP hB).2
  apply P.equivFin.injective
  by_cases hab : (s.symm a).val ≤ (s.symm b).val
  · rw [min_eq_left hab] at hj
    rw [max_eq_right hab] at hj'
    have h₁ := howner (show g (s (s.symm a)) ≤ g (s j) from hmon hj)
    have h₂ := howner (show g (s j) ≤ g (s (s.symm b)) from hmon hj')
    simp only [Equiv.apply_symm_apply, hoa, hob] at h₁ h₂
    exact le_antisymm h₂ h₁
  · have hba := le_of_not_ge hab
    rw [min_eq_right hba] at hj
    rw [max_eq_left hba] at hj'
    have h₁ := howner (show g (s (s.symm b)) ≤ g (s j) from hmon hj)
    have h₂ := howner (show g (s j) ≤ g (s (s.symm a)) from hmon hj')
    simp only [Equiv.apply_symm_apply, hoa, hob] at h₁ h₂
    exact le_antisymm h₂ h₁

private theorem mem_compatible (s : Equiv.Perm (Fin n)) :
    s ∈ CompatibleOrders P ↔ Contiguous s P := by
  classical
  simp [CompatibleOrders]

theorem induced_partition_mass_by_count (hn : 1 ≤ n) (hP : IsPartition P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    InducedPartitionMass q P = ((CompatibleOrders P).card : ℝ≥0∞) / n.factorial *
      (q ^ (n - P.card) * (1 - q) ^ (P.card - 1)) := by
  classical
  have hmass (s : Equiv.Perm (Fin n)) :
      OrderPartitionMass q s P =
        if Contiguous s P then q ^ (n - P.card) * (1 - q) ^ (P.card - 1) else 0 := by
    split
    · exact compatible_order_mass hn hP s ‹_› q hq hq1
    · have hex : ¬ (∃! cut : Cut n, Realizes s cut P) :=
        mt (unique_cut_pattern hP s).1 ‹_›
      have hc (cut : Cut n) : ¬ Realizes s cut P :=
        fun hc => hex ⟨cut, hc, fun _ h => realizes_cut_unique s h hc⟩
      simp [OrderPartitionMass, hc]
  unfold InducedPartitionMass
  simp only [hmass, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, CompatibleOrders, ENNReal.mul_div_right_comm]

theorem induced_partition_mass_pos (hn : 1 ≤ n) (hP : IsPartition P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) : 0 < InducedPartitionMass q P := by
  obtain ⟨s, hs⟩ := exists_compatible_order hP
  have hc := Finset.card_pos.mpr ⟨s, (mem_compatible s).2 hs⟩
  rw [induced_partition_mass_by_count hn hP q hq hq1]
  have hcard : ((CompatibleOrders P).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hdiv : 0 < ((CompatibleOrders P).card : ℝ≥0∞) / n.factorial :=
    ENNReal.div_pos hcard (ENNReal.natCast_ne_top _)
  have hpow : 0 < q ^ (n - P.card) * (1 - q) ^ (P.card - 1) :=
    ENNReal.mul_pos (ENNReal.pow_pos hq _).ne' (ENNReal.pow_pos (tsub_pos_of_lt hq1) _).ne'
  exact ENNReal.mul_pos hdiv.ne' hpow.ne'

/-- The conditional order distribution is uniform on the set of compatible orders. -/
theorem uniform_conditional_order_by_count (hn : 1 ≤ n) (hP : IsPartition P)
    (s : Equiv.Perm (Fin n)) (hs : Contiguous s P)
    (q : ℝ≥0∞) (hq : 0 < q) (hq1 : q < 1) :
    (OrderPartitionMass q s P / (n.factorial : ℝ≥0∞)) / InducedPartitionMass q P =
      1 / ((CompatibleOrders P).card : ℝ≥0∞) := by
  let w : ℝ≥0∞ := q ^ (n - P.card) * (1 - q) ^ (P.card - 1)
  let N : ℝ≥0∞ := n.factorial
  let K : ℝ≥0∞ := (CompatibleOrders P).card
  rw [compatible_order_mass hn hP s hs q hq hq1, induced_partition_mass_by_count hn hP q hq hq1]
  change w / N / (K / N * w) = 1 / K
  have hw : w ≤ 1 := by
    simpa only [one_mul] using mul_le_mul'
      (pow_le_one₀ zero_le hq1.le (n := n - P.card))
      (pow_le_one₀ zero_le tsub_le_self (n := P.card - 1) : (1 - q) ^ (P.card - 1) ≤ 1)
  have hwpos : 0 < w :=
    ENNReal.mul_pos (ENNReal.pow_pos hq _).ne' (ENNReal.pow_pos (tsub_pos_of_lt hq1) _).ne'
  have hN : N ≠ 0 := by
    change (n.factorial : ℝ≥0∞) ≠ 0
    exact_mod_cast Nat.factorial_ne_zero n
  have hdiv : 0 < w / N := ENNReal.div_pos hwpos.ne' (ENNReal.natCast_ne_top _)
  have hfinite : w / N < ∞ := ENNReal.div_lt_top (ne_top_of_le_ne_top ENNReal.one_ne_top hw) hN
  have hfactor : K / N * w = K * (w / N) := by
    simp only [ENNReal.div_eq_inv_mul]
    ac_rfl
  rw [hfactor]
  simpa only [one_mul] using ENNReal.mul_div_mul_right 1 K hdiv.ne' hfinite.ne

end CollapsePrior
