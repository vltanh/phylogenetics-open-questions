import PartitionIE.Defs

/-!
The finite algebraic core. The proof does not assume an optimization oracle or
the correctness of inclusion-exclusion; it applies Mathlib's proved finite
inclusion-exclusion theorem and expands the actual polynomial product.
This is a source-reviewed draft: compilation has deliberately not been run.
-/

open scoped BigOperators

namespace PartitionIE

noncomputable section
attribute [local instance] Classical.propDecidable

variable {c r : ℕ}

theorem totalSize_eq_sum_multiplicity (p : Plan c r) :
    totalSize p = ∑ x : Fin c, multiplicity p x := by
  classical
  calc
    totalSize p = ∑ i : Fin r, ∑ x : Fin c, if x ∈ p i then 1 else 0 := by
      simp [totalSize]
    _ = ∑ x : Fin c, ∑ i : Fin r, if x ∈ p i then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ x : Fin c, multiplicity p x := by
      simp [multiplicity]

theorem covers_iff_multiplicity_pos (p : Plan c r) :
    Covers p ↔ ∀ x : Fin c, 0 < multiplicity p x := by
  classical
  simp [Covers, multiplicity, Finset.card_pos, Finset.Nonempty]

theorem partition_covers {p : Plan c r} (h : ExactPartition p) : Covers p := by
  apply (covers_iff_multiplicity_pos p).2
  intro x
  rw [h x]
  exact Nat.zero_lt_one

theorem cover_size_le {p : Plan c r} (h : Covers p) : c ≤ totalSize p := by
  have hpos := (covers_iff_multiplicity_pos p).1 h
  calc
    c = ∑ _x : Fin c, 1 := by simp
    _ ≤ ∑ x : Fin c, multiplicity p x :=
      Finset.sum_le_sum fun x _ => hpos x
    _ = totalSize p := (totalSize_eq_sum_multiplicity p).symm

theorem partition_iff_cover_and_size (p : Plan c r) :
    ExactPartition p ↔ Covers p ∧ totalSize p = c := by
  classical
  constructor
  · intro h
    refine ⟨partition_covers h, ?_⟩
    rw [totalSize_eq_sum_multiplicity]
    simp only [ExactPartition] at h
    simp [h]
  · rintro ⟨hc, hs⟩ x
    have hpos := (covers_iff_multiplicity_pos p).1 hc
    by_contra hx
    have hlt : 1 < multiplicity p x := by
      have := hpos x
      omega
    have hsum : (∑ _y : Fin c, 1) < ∑ y : Fin c, multiplicity p y :=
      Finset.sum_lt_sum (fun y _ => hpos y) ⟨x, Finset.mem_univ x, hlt⟩
    have : c < totalSize p := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← totalSize_eq_sum_multiplicity] using hsum
    omega

/-- Paper Lemma 1: low degree plus coverage is equivalent to an exact partition. -/
theorem degree_rigidity (N q : ℕ) (w : Weights c r) (p : Plan c r)
    (hq : q ≤ N) (hc : Covers p) :
    encodedDegree N w p = (N + 1) * c + q ↔
      ExactPartition p ∧ totalCost w p = q := by
  constructor
  · intro hdeg
    have hsize : c ≤ totalSize p := cover_size_le hc
    have heq : totalSize p = c := by
      by_contra hne
      have hnext : c + 1 ≤ totalSize p := by omega
      have hmul := Nat.mul_le_mul_left (N + 1) hnext
      dsimp [encodedDegree] at hdeg
      nlinarith [Nat.zero_le (totalCost w p)]
    refine ⟨(partition_iff_cover_and_size p).2 ⟨hc, heq⟩, ?_⟩
    simpa [encodedDegree, heq] using hdeg
  · rintro ⟨hp, hw⟩
    have heq := (partition_iff_cover_and_size p).1 hp
    simp [encodedDegree, heq.2, hw]

theorem prod_monomials (N : ℕ) (w : Weights c r) (p : Plan c r) :
    (∏ i : Fin r, (Polynomial.X : Polynomial ℤ) ^ encodedWeight N w i (p i)) =
      Polynomial.X ^ encodedDegree N w p := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  simp [encodedWeight, encodedDegree, totalSize, totalCost,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem mem_missing (x : Fin c) (p : Plan c r) :
    p ∈ missing c r x ↔ ∀ i, x ∉ p i := by
  simp [missing]

theorem mem_missing_inter (Y : Finset (Fin c)) (p : Plan c r) :
    p ∈ Y.inf (missing c r) ↔ ∀ i, Disjoint (p i) Y := by
  classical
  simp only [Finset.mem_inf, mem_missing]
  constructor
  · intro h i
    exact Finset.disjoint_left.2 fun x hxp hxY => h x hxY i hxp
  · intro h x hxY i hxp
    exact Finset.disjoint_left.1 (h i) hxp hxY

theorem mem_cover_inter (p : Plan c r) :
    p ∈ (Finset.univ : Finset (Fin c)).inf (fun x => (missing c r x)ᶜ) ↔
      Covers p := by
  classical
  simp [Finset.mem_inf, mem_missing, Covers]

theorem sum_restrict {β A : Type*} [Fintype β] [DecidableEq β]
    [AddCommMonoid A] (s : Finset β) (f : β → A) :
    (∑ x ∈ s, f x) = ∑ x : β, if x ∈ s then f x else 0 := by
  classical
  symm
  rw [← Finset.sum_filter]
  simp

theorem prod_factors_eq_restricted (N : ℕ) (F : Families c r)
    (w : Weights c r) (Y : Finset (Fin c)) :
    (∏ i : Fin r, factor N F w i Y) =
      ∑ p ∈ Y.inf (missing c r), planMonomial N F w p := by
  classical
  rw [sum_restrict]
  simp only [factor]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.prod_ite_zero, prod_monomials]
  simp only [mem_missing_inter]
  simp only [forall_and]
  by_cases ha : ∀ i, p i∈F i <;> by_cases hd : ∀ i, Disjoint (p i) Y <;>
    simp only [planMonomial,Allowed,ha,hd,ite_true,ite_false,and_true,and_false,true_and,false_and,forall_const,ite_self] <;> simp

/-- Paper Theorem 2: the signed polynomial counts allowed full covers. -/
theorem signedPolynomial_eq_covers (N : ℕ) (F : Families c r)
    (w : Weights c r) :
    signedPolynomial N F w =
      ∑ p : Plan c r,
        if Covers p ∧ Allowed F p then Polynomial.X ^ encodedDegree N w p else 0 := by
  classical
  have h := Finset.inclusion_exclusion_sum_inf_compl
    (G := Polynomial ℤ) (Finset.univ : Finset (Fin c)) (missing c r)
    (planMonomial N F w)
  simp_rw [← prod_factors_eq_restricted] at h
  change _ = signedPolynomial N F w at h
  rw [← h, sum_restrict]
  apply Finset.sum_congr rfl
  intro p _
  simp only [mem_cover_inter]
  by_cases hc : Covers p <;> by_cases ha : Allowed F p <;>
    simp [hc, ha, planMonomial]

/-- Paper Theorem 2: each relevant coefficient counts exactly the feasible plans. -/
theorem coefficient_eq_count (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    (signedPolynomial N F w).coeff ((N + 1) * c + q) =
      ((Finset.univ.filter (Good F w q)).card : ℤ) := by
  classical
  rw [signedPolynomial_eq_covers, Polynomial.finsetSum_coeff]
  have hterm (p : Plan c r) :
      (if Covers p ∧ Allowed F p then
          (Polynomial.X : Polynomial ℤ) ^ encodedDegree N w p else 0).coeff
          ((N + 1) * c + q) = if Good F w q p then 1 else 0 := by
    by_cases ha : Allowed F p
    · by_cases hc : Covers p
      · have hiff := degree_rigidity N q w p hq hc
        have hiff' : (N + 1) * c + q = encodedDegree N w p ↔
            ExactPartition p ∧ totalCost w p = q :=
          eq_comm.trans hiff
        simp [hc, ha, Good, Polynomial.coeff_X_pow, hiff']
      · have hn : ¬ ExactPartition p := fun hp => hc (partition_covers hp)
        simp [hc, ha, hn, Good]
    · simp [ha, Good]
  simp_rw [hterm]
  exact Finset.sum_boole _ _

theorem coefficient_pos_iff (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    0 < (signedPolynomial N F w).coeff ((N + 1) * c + q) ↔
      ∃ p : Plan c r, Good F w q p := by
  rw [coefficient_eq_count N q F w hq]
  norm_cast
  simp [Finset.card_pos, Finset.Nonempty]

/-- Scanning the polynomial and scanning partitions give identical cost sets. -/
theorem algebraicCosts_eq_feasibleCosts (N : ℕ) (F : Families c r)
    (w : Weights c r) : algebraicCosts N F w = feasibleCosts N F w := by
  classical
  ext q
  simp only [algebraicCosts, feasibleCosts, Finset.mem_filter, Finset.mem_range]
  by_cases hq : q < N + 1
  · simp [hq, coefficient_pos_iff N q F w (by omega)]
  · simp [hq]

theorem allowed_refine_iff (F : Families c r) (p : Plan c r)
    (j : Fin r) (x : Fin c) (present : Bool) :
    Allowed (refine F j x present) p ↔
      Allowed F p ∧ decide (x ∈ p j) = present := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst i
        exact (show p j∈F j ∧ decide (x∈p j)=present from by simpa [refine] using h j).1
      · simpa [refine, hi] using h i
    · exact (show p j∈F j ∧ decide (x∈p j)=present from by simpa [refine] using h j).2
  · rintro ⟨h, hx⟩ i
    by_cases hi : i = j
    · subst i
      simpa [refine] using And.intro (h j) hx
    · simpa [refine, hi] using h i

/-- Paper Proposition 4: an exact membership decision preserves a feasible branch. -/
theorem witness_split_iff (F : Families c r) (w : Weights c r)
    (q : ℕ) (j : Fin r) (x : Fin c) :
    (∃ p : Plan c r, Good F w q p) ↔
      (∃ p : Plan c r, Good (refine F j x true) w q p) ∨
      (∃ p : Plan c r, Good (refine F j x false) w q p) := by
  classical
  simp only [Good, allowed_refine_iff]
  constructor
  · rintro ⟨p, hp, hpart, hcost⟩
    by_cases hx : x ∈ p j
    · exact Or.inl ⟨p, ⟨hp, by simp [hx]⟩, hpart, hcost⟩
    · exact Or.inr ⟨p, ⟨hp, by simp [hx]⟩, hpart, hcost⟩
  · rintro (⟨p, ⟨hp, _⟩, hpart, hcost⟩ | ⟨p, ⟨hp, _⟩, hpart, hcost⟩)
    · exact ⟨p, hp, hpart, hcost⟩
    · exact ⟨p, hp, hpart, hcost⟩

end
end PartitionIE
