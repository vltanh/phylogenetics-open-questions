module

public import OneComponentNormal.TableDefs
public import OneComponentNormal.Insert
public import OneComponentNormal.GraphCount

@[expose] public noncomputable section

namespace OneComponentNormal.Core

open Finset

/-- `thm:paired` The paired recurrence only visits smaller ordinary counts. -/
theorem paired_recurrence (o d : ℕ) :
    scalarCount o 0 d = pairedStep (fun a l => scalarCount a 0 l) o d := by
  rw [root_sum]
  simp only [forkTotal, forkCell, pairedStep, splitStep, zero_mul, add_zero, true_and,
    sum_range_one, Nat.choose_zero_right, one_mul, Nat.sub_zero, zero_add]
  refine congrArg₂ (· + ·) rfl ?_
  refine sum_congr rfl fun a _ => congrArg₂ (· * ·) rfl ?_
  refine sum_congr rfl fun l _ => congrArg₂ (· * ·) rfl ?_
  refine sum_congr rfl fun r _ => congrArg₂ (· * ·) rfl ?_
  exact congrArg₂ (· * ·) (single_factor ..) (single_factor ..)

theorem facts_get {i n : ℕ} (hi : i ≤ 2 * n) : (facts n)[i]?.getD 0 = i.factorial := by
  have h : i < (facts n).size := by simp only [facts, Array.size_ofFn]; omega
  rw [Array.getElem?_eq_getElem h]
  simp [facts]

theorem binom_spec {n i j : ℕ} (h₁ : j ≤ i) (h₂ : i ≤ 2 * n) :
    binom (facts n) i j = i.choose j := by
  unfold binom
  rw [facts_get h₂, facts_get (by omega), facts_get (by omega),
    Nat.choose_eq_factorial_div_factorial h₁]

theorem rising_spec {n i j : ℕ} (h₁ : 1 ≤ i) (h₂ : i + j - 1 ≤ 2 * n) :
    rising (facts n) i j = i.ascFactorial j := by
  unfold rising
  rw [facts_get h₂, facts_get (by omega)]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [Nat.ascFactorial_eq_div, show a.succ + j - 1 = a + j by omega, Nat.succ_sub_one]

theorem step_spec {n o d : ℕ} (h : o + d ≤ n) (T : Array (Array ℕ))
    (ht : ∀ a < o, ∀ b ≤ d, lookup T a b = scalarCount a 0 b) :
    splitStep (binom (facts n)) (rising (facts n)) (lookup T) o d = scalarCount o 0 d := by
  rw [paired_recurrence o d]
  unfold pairedStep splitStep
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun a ha => ?_)
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp ha
  refine congrArg₂ (· * ·) (binom_spec (by omega) (by omega)) (sum_congr rfl fun l hl => ?_)
  have := mem_range.mp hl
  refine congrArg₂ (· * ·) (binom_spec (by omega) (by omega)) (sum_congr rfl fun r hr => ?_)
  have := mem_range.mp hr
  rw [binom_spec (by omega) (by omega), rising_spec (by omega) (by omega),
    rising_spec (by omega) (by omega), ht _ h₂ _ (by omega), ht _ (by omega) _ (by omega)]

@[simp] theorem table_size (A : Array ℕ) (k m : ℕ) : (table A k m).size = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [table, Array.size_push, ih]

/-- `thm:table` Every cell of the bottom-up array equals the independent specification. -/
theorem table_correct (n k m : ℕ) (hm : m + k ≤ n + 1) (o d : ℕ)
    (ho : o < m) (hd : d ≤ k) :
    lookup (table (facts n) k m) o d = scalarCount o 0 d := by
  induction m generalizing o d with
  | zero => omega
  | succ m ih =>
    rw [table]
    unfold lookup
    simp only [Array.getElem?_push, table_size]
    split
    · rename_i h
      subst o
      simp only [Option.getD_some]
      rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; omega), Array.getElem_ofFn]
      exact step_spec (by omega) _ fun a ha b hb =>
        ih (by omega) a b ha (by omega)
    · exact ih (by omega) o d (by omega) hd

/-- `thm:table` The program counts graph isomorphism classes on any finite taxon set. -/
theorem tabulated_correct (X : Finset ℕ) (k : ℕ) :
    tabulated X.card k = Network.graphCount X k := by
  rw [Network.graph_count, networkCount_eq_choose_mul]
  unfold tabulated
  split
  · rename_i hk
    dsimp only
    rw [binom_spec (n := X.card) hk (by omega), table_correct _ _ _ (by omega) _ _ (by omega) le_rfl]
  · rename_i hk
    rw [Nat.choose_eq_zero_of_lt (by omega : X.card < k), zero_mul]

end OneComponentNormal.Core
