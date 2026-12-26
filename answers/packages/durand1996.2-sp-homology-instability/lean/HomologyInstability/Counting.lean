import HomologyInstability.Defs

namespace HomologyInstability

open Finset
open scoped BigOperators

lemma interval_card (N a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    (univ.filter fun p : Fin N => a ≤ p.val ∧ p.val < b).card = b - a := by
  classical
  calc
    _ = (range (b - a)).card := by
      apply card_bij (fun p _ => p.val - a)
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp only [mem_range]
        omega
      · intro p hp r hr he
        simp only [mem_filter, mem_univ, true_and] at hp hr
        apply Fin.ext
        omega
      · intro z hz
        simp only [mem_range] at hz
        let p : Fin N := ⟨a + z, by omega⟩
        refine ⟨p, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, p]
          omega
        · simp [p]
    _ = b - a := card_range _

lemma local_cost (x y : Cell) :
    (if x ≠ y then 1 else 0 : ℕ) =
      (if x ≠ none ∧ y ≠ none ∧ x ≠ y then 1 else 0) +
      (if x ≠ none ∧ y = none then 1 else 0) +
      (if y ≠ none ∧ x = none then 1 else 0) := by
  fin_cases x <;> fin_cases y <;> decide

lemma local_balance (x y : Cell) :
    (if x ≠ none then 1 else 0 : ℕ) +
        (if y ≠ none ∧ x = none then 1 else 0) =
      (if y ≠ none then 1 else 0) +
        (if x ≠ none ∧ y = none then 1 else 0) := by
  fin_cases x <;> fin_cases y <;> decide

lemma local_countC (x y : Cell) :
    (if x = some .c then 1 else 0 : ℕ) ≤
      (if y = some .c then 1 else 0) +
      (if x ≠ none ∧ y ≠ none ∧ x ≠ y then 1 else 0) +
      (if x ≠ none ∧ y = none then 1 else 0) := by
  fin_cases x <;> fin_cases y <;> decide

lemma pair_cost_decomposition {ι : Type*} [Fintype ι] (x y : ι → Cell) :
    pairCost x y = mismatch x y + leftGap x y + leftGap y x := by
  classical
  unfold pairCost mismatch leftGap
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun c _ => local_cost (x c) (y c))

lemma present_balance {ι : Type*} [Fintype ι] (x y : ι → Cell) :
    present x + leftGap y x = present y + leftGap x y := by
  classical
  unfold present leftGap
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun c _ => local_balance (x c) (y c))

lemma countC_bound {ι : Type*} [Fintype ι] (x y : ι → Cell) :
    countC x ≤ countC y + mismatch x y + leftGap x y := by
  classical
  unfold countC mismatch leftGap
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum (fun c _ => local_countC (x c) (y c))

lemma mismatch_symm {ι : Type*} [Fintype ι] (x y : ι → Cell) :
    mismatch x y = mismatch y x := by
  classical
  unfold mismatch
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨hx, hy, hxy⟩ <;>
    exact ⟨hy, hx, Ne.symm hxy⟩

lemma pair_cost_symm {ι : Type*} [Fintype ι] (x y : ι → Cell) :
    pairCost x y = pairCost y x := by
  classical
  unfold pairCost
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  exact ne_comm

/-- Equal row lengths make the two one-sided gap counts equal. -/
theorem pair_gap_counts_equal {ι : Type*} [Fintype ι] (x y : ι → Cell)
    (hlen : present x = present y) : leftGap x y = leftGap y x := by
  have h := present_balance x y
  omega

/-- The key stability inequality is stronger than the mere count-difference
    bound: every one-sided gap contributes one unit of strict excess. -/
theorem count_difference_bound {ι : Type*} [Fintype ι] (x y : ι → Cell)
    (hlen : present x = present y) {d : ℕ}
    (hd : countC y = countC x + d) :
    d + leftGap x y ≤ pairCost x y := by
  have ht := pair_gap_counts_equal x y hlen
  have hc := countC_bound y x
  have hm := mismatch_symm y x
  have hs := pair_cost_decomposition x y
  omega

lemma present_alignment {k n q : ℕ} (A : Alignment k n q) (i : Fin k) :
    present (A.cell i) = wordLength k n q := by
  classical
  have he : (univ.filter fun c => A.cell i c ≠ none) =
      univ.image (A.place i) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hc
      obtain ⟨p, hp⟩ := A.no_extra i c hc
      exact ⟨p, hp⟩
    · rintro ⟨p, rfl⟩
      rw [A.on_residue]
      simp
  unfold present
  rw [he, card_image_of_injective _ (A.strict i).injective]
  simp

lemma word_countC {k n q : ℕ} (i : Fin k) :
    (univ.filter fun p : Fin (wordLength k n q) => word k n q i p = .c).card =
      n + q * i.val := by
  classical
  have hi : i.val ≤ k - 1 := by omega
  have hqi := Nat.mul_le_mul_left q hi
  have he : (univ.filter fun p : Fin (wordLength k n q) =>
      word k n q i p = .c) =
      univ.filter (fun p => 0 ≤ p.val ∧ p.val < n + q * i.val) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Nat.zero_le]
    by_cases h : p.val < n + q * i.val
    · simp [word, h]
    · simp [word, h]
  rw [he, interval_card _ _ _ (by omega) (by unfold wordLength; omega)]
  omega

lemma countC_alignment {k n q : ℕ} (A : Alignment k n q) (i : Fin k) :
    countC (A.cell i) = n + q * i.val := by
  classical
  have he : (univ.filter fun c => A.cell i c = some .c) =
      (univ.filter fun p => word k n q i p = .c).image (A.place i) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hc
      have hn : A.cell i c ≠ none := by rw [hc]; simp
      obtain ⟨p, hp⟩ := A.no_extra i c hn
      refine ⟨p, ?_, hp⟩
      have h := A.on_residue i p
      rw [hp, hc] at h
      exact Option.some.inj h.symm
    · rintro ⟨p, hp, rfl⟩
      rw [A.on_residue, hp]
  unfold countC
  rw [he, card_image_of_injective _ (A.strict i).injective, word_countC]

theorem alignment_pair_lower_bound {k n q : ℕ} (A : Alignment k n q)
    (i j : Fin k) (hij : i ≤ j) :
    q * (j.val - i.val) + leftGap (A.cell i) (A.cell j) ≤
      pairCost (A.cell i) (A.cell j) := by
  apply count_difference_bound
  · rw [present_alignment, present_alignment]
  · rw [countC_alignment, countC_alignment]
    have hd : q * j.val = q * i.val + q * (j.val - i.val) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega

theorem sp_lower_bound {k n q : ℕ} (A : Alignment k n q) :
    optimumCost k q ≤ spCost A := by
  classical
  unfold optimumCost spread spCost
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  have h := alignment_pair_lower_bound A p.val.1 p.val.2 (le_of_lt p.property)
  omega

lemma gap_zero_none_iff {ι : Type*} [Fintype ι] (x y : ι → Cell)
    (hxy : leftGap x y = 0) (hyx : leftGap y x = 0) (c : ι) :
    x c = none ↔ y c = none := by
  classical
  have h₁ : ∀ c, ¬(x c ≠ none ∧ y c = none) := by
    simpa [leftGap, card_eq_zero, filter_eq_empty_iff] using hxy
  have h₂ : ∀ c, ¬(y c ≠ none ∧ x c = none) := by
    simpa [leftGap, card_eq_zero, filter_eq_empty_iff] using hyx
  constructor <;> intro h
  · by_contra hn
    exact h₂ c ⟨hn, h⟩
  · by_contra hn
    exact h₁ c ⟨hn, h⟩

/-- Optimality forces every matrix column to contain a residue in every row. -/
theorem optimum_no_gaps {k n q : ℕ} (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) :
    ∀ i c, A.cell i c ≠ none := by
  classical
  have hle : ∀ p : RowPair k,
      q * (p.val.2.val - p.val.1.val) ≤
        pairCost (A.cell p.val.1) (A.cell p.val.2) := by
    intro p
    have h := alignment_pair_lower_bound A p.val.1 p.val.2 (le_of_lt p.property)
    omega
  have hsum : (∑ p : RowPair k, q * (p.val.2.val - p.val.1.val)) =
      ∑ p : RowPair k, pairCost (A.cell p.val.1) (A.cell p.val.2) := by
    simpa [spCost, optimumCost, spread, mul_sum] using hopt.symm
  have heq : ∀ p : RowPair k,
      q * (p.val.2.val - p.val.1.val) =
        pairCost (A.cell p.val.1) (A.cell p.val.2) := by
    exact fun p => (sum_eq_sum_iff_of_le (fun p _ => hle p)).1 hsum p (mem_univ p)
  have masks : ∀ i j : Fin k, ∀ c, A.cell i c = none ↔ A.cell j c = none := by
    intro i j c
    by_cases hij : i = j
    · subst j
      rfl
    have ordered : ∀ a b : Fin k, a < b →
        (A.cell a c = none ↔ A.cell b c = none) := by
      intro a b hab
      let p : RowPair k := ⟨(a, b), hab⟩
      have he := heq p
      have hl := alignment_pair_lower_bound A a b (le_of_lt hab)
      have ht := pair_gap_counts_equal (A.cell a) (A.cell b)
        (by rw [present_alignment, present_alignment])
      have hz : leftGap (A.cell a) (A.cell b) = 0 := by
        dsimp [p] at he
        omega
      exact gap_zero_none_iff _ _ hz (by omega) c
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered i j h
    · exact (ordered j i h).symm
  intro i c hi
  obtain ⟨j, p, hp⟩ := A.no_empty c
  have hj := (masks i j c).1 hi
  have hr := A.on_residue j p
  rw [hp, hj] at hr
  cases hr

theorem optimum_diagonal {k n q : ℕ} (hk : 0 < k) (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) : Diagonal A := by
  classical
  have hnogap := optimum_no_gaps A hopt
  let i₀ : Fin k := ⟨0, hk⟩
  have hw : A.width = wordLength k n q := by
    have h := present_alignment A i₀
    have hall : present (A.cell i₀) = A.width := by
      simp [present, hnogap]
    omega
  intro i j p
  have hi : Fin.cast hw (A.place i p) = p :=
    ((Fin.cast_strictMono hw).comp (A.strict i)).apply_eq
  have hj : Fin.cast hw (A.place j p) = p :=
    ((Fin.cast_strictMono hw).comp (A.strict j)).apply_eq
  exact (Fin.cast_injective hw) (hi.trans hj.symm)

theorem optimum_homology {k n q : ℕ} (hk : 0 < k) (A : Alignment k n q)
    (hopt : spCost A = optimumCost k q) (i j : Fin k)
    (p r : Fin (wordLength k n q)) :
    Homologous A i j p r ↔ p = r := by
  have hd := optimum_diagonal hk A hopt
  unfold Homologous
  rw [hd i j p]
  exact (A.strict j).injective.eq_iff

theorem distinct_input_rows {k n q : ℕ} (hq : 0 < q) (i j : Fin k)
    (hij : i ≠ j) : word k n q i ≠ word k n q j := by
  intro he
  have hi := word_countC (k := k) (n := n) (q := q) i
  have hj := word_countC (k := k) (n := n) (q := q) j
  rw [he] at hi
  have hm : n + q * i.val = n + q * j.val := hi.symm.trans hj
  have hv : i.val = j.val := by nlinarith
  exact hij (Fin.ext hv)

end HomologyInstability
