module

public import QuasiOctree.Suffix

public section

open scoped BigOperators

namespace QuasiOctree

/-- A block successor lies in the same block or its upper shell. -/
theorem dependency_in_block_or_halo (P : Problem 3) (B : Box)
    (x : Coordinate 3) (a : Mask 3)
    (hx : B.contains x) (ha : legal P Finset.univ x a) :
    B.contains (advance x a) ∨ B.halo P (advance x a) := by
  by_cases h : B.contains (advance x a)
  · exact Or.inl h
  · refine Or.inr ⟨h, ha.2.2, ?_⟩
    intro i
    have hi := hx i
    unfold advance
    split <;> omega

/-- The attaining suffix values satisfy the Bellman equations at every feasible block cell. -/
theorem suffix_bellman (P : Problem 3) (B : Box) :
    BellmanOn P B (suffix P Finset.univ) := by
  intro x p _ hx
  by_cases hfin : finishedOn P Finset.univ x
  · simpa only [hfin, ite_true] using suffix_terminal P Finset.univ x p hfin
  · simp only [hfin, ite_false]
    let values : Set ℝ := {v | ∃ a, legal P Finset.univ x a ∧
      v = column P Finset.univ x p a + suffix P Finset.univ (advance x a) a}
    change suffix P Finset.univ x p = sInf values
    obtain ⟨path, hc, he⟩ := suffix_attained P Finset.univ x p hx
    cases path with
    | nil => exact (hfin hc).elim
    | cons a rest =>
      obtain ⟨ha, hrest⟩ := hc
      have hm : column P Finset.univ x p a + suffix P Finset.univ (advance x a) a ∈ values :=
        ⟨a, ha, rfl⟩
      have hlower : ∀ v ∈ values, suffix P Finset.univ x p ≤ v := by
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨tail, htail, hcost⟩ := suffix_attained P Finset.univ (advance x b) b hb.2.2
        rw [hcost]
        exact suffix_le_cost P Finset.univ x p (path := b :: tail) ⟨hb, htail⟩
      refine le_antisymm (le_csInf ⟨_, hm⟩ hlower) ?_
      apply (csInf_le ⟨_, hlower⟩ hm).trans
      rw [he, cost]
      exact add_le_add_right (suffix_le_cost P Finset.univ (advance x a) a hrest) _

/-- Exact shell values uniquely determine every interior Bellman table entry. -/
theorem regeneration_unique (P : Problem 3) (B : Box)
    (first second : Coordinate 3 → Mask 3 → ℝ)
    (hf : BellmanOn P B first) (hs : BellmanOn P B second)
    (hh : ∀ x p, B.halo P x → first x p = second x p) :
    ∀ x p, B.contains x → boundedOn P Finset.univ x → first x p = second x p := by
  suffices ∀ r : ℕ, ∀ x p, remaining P Finset.univ x = r →
      B.contains x → boundedOn P Finset.univ x → first x p = second x p from
    fun x p hx hb => this _ x p rfl hx hb
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro x p he hx hb
    have hfirst := hf x p hx hb
    have hsecond := hs x p hx hb
    by_cases h : finishedOn P Finset.univ x
    · simp only [h, ite_true] at hfirst hsecond
      exact hfirst.trans hsecond.symm
    · simp only [h, ite_false] at hfirst hsecond
      rw [hfirst, hsecond]
      congr 1
      have hstep (a : Mask 3) (ha : legal P Finset.univ x a) :
          first (advance x a) a = second (advance x a) a := by
        rcases dependency_in_block_or_halo P B x a hx ha with hinside | hhalo
        · exact ih _ (he ▸ remaining_decreases P Finset.univ x a ha) _ _ rfl hinside ha.2.2
        · exact hh _ _ hhalo
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ha, hv⟩
        exact ⟨a, ha, (hstep a ha) ▸ hv⟩
      · rintro ⟨a, ha, hv⟩
        exact ⟨a, ha, (hstep a ha).symm ▸ hv⟩

private theorem geometric_le_two (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / 4 : ℝ) ^ j) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ, ← Finset.sum_mul]
    norm_num
    linarith

/-- The sum of retained surface areas along geometrically shrinking levels is quadratic. -/
theorem retained_surface_bound (L levels : ℕ) (hL : 1 ≤ L) (hn : levels ≤ L) :
    (∑ j ∈ Finset.range (levels + 1), (extentAt L j + 1) ^ 2) ≤ 36 * L ^ 2 := by
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hnum : (levels : ℝ) ≤ L := by exact_mod_cast hn
  have hLsq : (L : ℝ) ≤ (L : ℝ)^2 := by nlinarith [sq_nonneg ((L : ℝ) - 1)]
  have hsingle (j : ℕ) : ((extentAt L j : ℝ) + 1) ^ 2 ≤
      2 * (L : ℝ) ^ 2 * (1 / 4 : ℝ) ^ j + 8 := by
    have hpow : 0 < (2 : ℝ) ^ j := by positivity
    have hdiv : (extentAt L j : ℝ) ≤ (L : ℝ) / (2 : ℝ) ^ j + 1 := by
      have hn : extentAt L j * (2 : ℕ) ^ j ≤ L + (2 : ℕ)^j := by
        unfold extentAt
        exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      have hr : (extentAt L j : ℝ) * (2 : ℝ)^j ≤ (L : ℝ) + (2 : ℝ)^j := by exact_mod_cast hn
      calc
        _ ≤ ((L : ℝ) + (2 : ℝ)^j) / (2 : ℝ)^j := (le_div_iff₀ hpow).mpr hr
        _ = _ := by rw [add_div, div_self hpow.ne']
    have hnonneg : 0 ≤ (L : ℝ) / (2 : ℝ) ^ j := by positivity
    have hs : ((extentAt L j : ℝ) + 1)^2 ≤ ((L : ℝ) / (2 : ℝ)^j + 2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have he : (((L : ℝ) / (2 : ℝ)^j)^2) = (L : ℝ)^2 * (1/4 : ℝ)^j := by
      rw [div_pow, pow_right_comm, show (2 : ℝ)^2 = 4 by norm_num, div_pow, one_pow, ← div_eq_mul_one_div]
    calc
      _ ≤ _ := hs
      _ ≤ 2 * ((L : ℝ) / (2 : ℝ)^j)^2 + 8 := by
        nlinarith [sq_nonneg ((L : ℝ) / (2 : ℝ)^j - 2)]
      _ = _ := by rw [he]; ring
  calc
    _ ≤ ∑ j ∈ Finset.range (levels + 1), (2 * (L : ℝ)^2 * (1 / 4 : ℝ)^j + 8) :=
      Finset.sum_le_sum fun j _ => hsingle j
    _ = 2 * (L : ℝ)^2 * (∑ j ∈ Finset.range (levels+1), (1 / 4 : ℝ)^j) +
        ((levels : ℝ) + 1) * 8 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    _ ≤ 4 * (L : ℝ)^2 + ((levels : ℝ) + 1) * 8 := by
      have hgeom := mul_le_mul_of_nonneg_left (geometric_le_two (levels+1)) (by positivity : 0 ≤ 2 * (L : ℝ)^2)
      linarith
    _ ≤ _ := by nlinarith

end QuasiOctree
