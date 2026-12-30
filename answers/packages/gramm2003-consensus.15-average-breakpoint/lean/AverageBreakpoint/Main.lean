module

public import AverageBreakpoint.Defs

@[expose] public section

namespace AverageBreakpoint

open scoped BigOperators

private theorem indicator_sum {E : Type*} (S : Finset E) (p : E → Prop) [DecidablePred p] :
    (∑ e ∈ S, if p e then 1 else 0) = (S.filter p).card := by
  rw [← Finset.sum_filter]
  simp

private theorem distance_symm {E : Type*} [DecidableEq E] {A B : Finset E}
    (h : A.card = B.card) : distance A B = distance B A := by
  simpa [distance] using (Finset.card_sdiff_eq_card_sdiff_iff.mpr h)

private theorem distance_triangle {E : Type*} [DecidableEq E] (A B C : Finset E) :
    distance A C ≤ distance A B + distance B C := by
  have hs : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro e he
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp he
    by_cases hb : e ∈ B
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hn⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hb⟩)
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

private theorem weight_add_absent {ι E : Type*} [Fintype ι] [DecidableEq E]
    (P : ι → Finset E) (e : E) :
    weight P e + (∑ i, if e ∈ P i then 0 else 1) = Fintype.card ι := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : ι, 1 := Finset.sum_congr rfl (by intro i _; by_cases h : e ∈ P i <;> simp [h])
    _ = _ := by simp

private theorem omitted_weight {ι E : Type*} [Fintype ι] [DecidableEq E]
    (P : ι → Finset E) (M : Finset E) :
    ∑ e ∈ Finset.univ.biUnion P \ M, weight P e = cost P M := by
  unfold weight cost
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [indicator_sum]
  congr 1
  ext e
  have hs (h : e ∈ P i) : e ∈ Finset.univ.biUnion P :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩
  simpa [distance, Finset.mem_sdiff, and_assoc, and_left_comm] using
    (show (e ∈ Finset.univ.biUnion P ∧ e ∉ M ∧ e ∈ P i) ↔ (e ∈ P i ∧ e ∉ M) from
      ⟨fun ⟨_, hm, hp⟩ => ⟨hp, hm⟩, fun ⟨hp, hm⟩ => ⟨hs hp, hm, hp⟩⟩)

private theorem retained_deficit {ι E : Type*} [Fintype ι] [DecidableEq E]
    (P : ι → Finset E) (M : Finset E) (hcard : ∀ i, (P i).card = M.card) :
    ∑ e ∈ M, (Fintype.card ι - weight P e) = cost P M := by
  unfold cost
  calc
    _ = ∑ e ∈ M, ∑ i, if e ∈ P i then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro e _
      have h := weight_add_absent P e
      omega
    _ = ∑ i, ∑ e ∈ M, if e ∈ P i then 0 else 1 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show (∑ e ∈ M, if e ∈ P i then 0 else 1) =
        ∑ e ∈ M, if e ∉ P i then 1 else 0 by
          apply Finset.sum_congr rfl
          intro e _
          by_cases h : e ∈ P i <;> simp [h]]
      rw [indicator_sum]
      simpa [distance, Finset.sdiff_eq_filter] using distance_symm (hcard i).symm

private theorem sum_lower_bound {E : Type*} (s : Finset E) (w : E → ℕ) (k q : ℕ)
    (h : ∀ e ∈ s, k ≤ q * w e) : s.card * k ≤ q * ∑ e ∈ s, w e := by
  rw [Finset.mul_sum, ← Finset.sum_const_nat (fun _ _ => rfl)]
  exact Finset.sum_le_sum h

theorem frequency_bounds {ι E : Type*} [Fintype ι] [DecidableEq E]
    (P : ι → Finset E) (M : Finset E) (d : ℕ)
    (hcard : ∀ i, (P i).card = M.card) (hd : cost P M ≤ d) :
    (medium P).card * Fintype.card ι ≤ 8 * d ∧
    (light P M).card * Fintype.card ι ≤ 2 * d := by
  let B := medium P
  let k := Fintype.card ι
  let deficit := fun e => k - weight P e
  have hretain : ∑ e ∈ M, deficit e = cost P M := retained_deficit P M hcard
  have hmissing : ∑ e ∈ Finset.univ.biUnion P \ M, weight P e = cost P M :=
    omitted_weight P M
  have h1 := sum_lower_bound (B ∩ M) deficit k 6 (by
    intro e he
    have hw := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2.2
    have hk := weight_add_absent P e
    dsimp [k, deficit]
    omega)
  have h2 := sum_lower_bound (B \ M) (weight P) k 2 (by
    intro e he
    have hw := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2.1
    dsimp [k]
    omega)
  have h3 := sum_lower_bound (light P M) deficit k 2 (by
    intro e he
    have hw := (Finset.mem_filter.mp he).2
    dsimp [k, deficit]
    omega)
  have hsum1 : ∑ e ∈ B ∩ M, deficit e ≤ ∑ e ∈ M, deficit e :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hsum2 : ∑ e ∈ B \ M, weight P e ≤ ∑ e ∈ Finset.univ.biUnion P \ M, weight P e :=
    Finset.sum_le_sum_of_subset fun _ he =>
      Finset.mem_sdiff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1, (Finset.mem_sdiff.mp he).2⟩
  have hsum3 : ∑ e ∈ light P M, deficit e ≤ ∑ e ∈ M, deficit e :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsplit := Finset.card_sdiff_add_card_inter B M
  change B.card * k ≤ 8 * d ∧ (light P M).card * k ≤ 2 * d
  rw [← hsplit, add_mul]
  omega

theorem exchange_gain (k w x y z : ℤ) (hh : 5 * k < 6 * w)
    (hx : x ≤ k - w) (hy : y ≤ k - w) (hz : 2 * z ≤ k) :
    x + y + z < w := by
  omega

theorem table_bound {E : Type*} (B : Finset E) (r ports : ℕ) (components : Finset E → ℕ) :
    tableSlots B r ports components ≤ 2 ^ (10 * r) * ports ^ 3 := by
  unfold tableSlots
  split_ifs with h
  · exact Nat.zero_le _
  · calc
      _ ≤ ∑ _ ∈ B.powerset, 2 ^ (2 * r) * ports ^ 3 := by
        apply Finset.sum_le_sum
        intro F _
        split_ifs with hF
        · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hF)
        · exact Nat.zero_le _
      _ = 2 ^ (B.card + 2 * r) * ports ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.pow_add, mul_assoc]
        norm_cast
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem dispersion_bounds {ι E : Type*} [Fintype ι] [DecidableEq E]
    (P : ι → Finset E) (M : Finset E) (hcard : ∀ i, (P i).card = M.card)
    (hbest : ∀ i, cost P M ≤ cost P (P i)) :
    Fintype.card ι * cost P M ≤ (∑ i, cost P (P i)) ∧
    (∑ i, cost P (P i)) ≤ 2 * (Fintype.card ι * cost P M) := by
  have const_sum (x : ℕ) : (∑ _ : ι, x) = Fintype.card ι * x := by simp
  constructor
  · rw [← const_sum]
    exact Finset.sum_le_sum fun i _ => hbest i
  · have h (i : ι) : cost P (P i) ≤ cost P M + Fintype.card ι * distance M (P i) := by
      unfold cost
      rw [← const_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => distance_triangle (P j) M (P i)
    have hrev : (∑ i, distance M (P i)) = cost P M :=
      Finset.sum_congr rfl fun i _ => distance_symm (hcard i).symm
    calc
      _ ≤ ∑ i, (cost P M + Fintype.card ι * distance M (P i)) :=
        Finset.sum_le_sum fun i _ => h i
      _ = _ := by
        rw [Finset.sum_add_distrib, const_sum, ← Finset.mul_sum, hrev, two_mul]

end AverageBreakpoint
