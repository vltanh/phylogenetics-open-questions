module
public import LCSThreshold.Local
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LCSThreshold
open Finset Filter
open scoped Classical

private theorem append_le {n k : ℕ} (x y : Word n) (u v : Word k) :
    lcs x y + lcs u v ≤ lcs (Fin.append x u) (Fin.append y v) := by
  obtain ⟨a, ax, ay⟩ := lcs_witness x y
  obtain ⟨b, bu, bv⟩ := lcs_witness u v
  refine le_sup (f := id) (b := lcs x y + lcs u v) (mem_filter.mpr ⟨?_, Fin.append a b, ?_⟩)
  · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add (lcs_le x y) (lcs_le u v)))
  · simp only [List.ofFn_fin_append]
    exact ⟨ax.append bu, ay.append bv⟩

private theorem avg_prod_add {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A → ℝ) (g : B → ℝ) :
    avg f + avg g = avg (fun p : A × B => f p.1 + g p.2) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    Fintype.card_prod, Nat.cast_mul]
  have hA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem superadd (n k : ℕ) :
    expectedLcs n + expectedLcs k ≤ expectedLcs (n+k) := by
  let e : WordPair n × WordPair k ≃ WordPair (n+k) :=
    (Equiv.prodProdProdComm (Word n) (Word n) (Word k) (Word k)).trans
      (Equiv.prodCongr (Fin.appendEquiv n k) (Fin.appendEquiv n k))
  let f := fun m (xy : WordPair m) => (lcs xy.1 xy.2 : ℝ)
  change avg (f n) + avg (f k) ≤ avg (f (n+k))
  rw [avg_prod_add]
  unfold avg
  rw [← e.sum_comp (f (n+k)), ← Fintype.card_congr e]
  refine div_le_div_of_nonneg_right (sum_le_sum fun xy _ => ?_) (by positivity)
  change (lcs xy.1.1 xy.1.2 : ℝ) + lcs xy.2.1 xy.2.2 ≤
    (lcs (Fin.append xy.1.1 xy.2.1) (Fin.append xy.1.2 xy.2.2) : ℝ)
  exact_mod_cast append_le xy.1.1 xy.1.2 xy.2.1 xy.2.2

private theorem normalized_le_one (n : ℕ) : normalizedExpectation n ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  unfold expectedLcs
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _ : WordPair n, (n : ℝ) := by
      refine sum_le_sum fun xy _ => ?_
      exact_mod_cast lcs_le xy.1 xy.2
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem bounded : BddAbove (Set.range fun n : ℕ => normalizedExpectation (n + 1)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact normalized_le_one _

private theorem normalized_le_constant {n : ℕ} (hn : 0 < n) :
    normalizedExpectation n ≤ lcsConstant := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact le_csSup bounded ⟨k, rfl⟩

theorem constant_is_limit :
    Tendsto normalizedExpectation atTop (nhds lcsConstant) := by
  have h : Subadditive (fun n => -expectedLcs n) := by
    intro n k
    simpa only [neg_add] using neg_le_neg (superadd n k)
  have hb : BddBelow (Set.range fun n : ℕ => -expectedLcs n / (n : ℝ)) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [neg_div, normalizedExpectation] using neg_le_neg (normalized_le_one n)
  have ht : Tendsto normalizedExpectation atTop (nhds (-h.lim)) := by
    unfold normalizedExpectation
    simpa only [neg_div, neg_neg] using (h.tendsto_lim hb).neg
  have he : -h.lim = lcsConstant := by
    apply le_antisymm
    · exact le_of_tendsto ht ((eventually_gt_atTop 0).mono fun _ hn => normalized_le_constant hn)
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩
      simpa only [neg_div, neg_neg, normalizedExpectation] using
        neg_le_neg (h.lim_le_div hb (Nat.succ_ne_zero n))
  rwa [he] at ht

theorem finite_threshold_witness (r : ℝ) :
    r < lcsConstant ↔ ∃ n : ℕ, 0 < n ∧ r < normalizedExpectation n := by
  constructor
  · intro hr
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hr
    exact ⟨n+1, Nat.succ_pos _, h⟩
  · rintro ⟨n, hn, h⟩
    exact h.trans_le (normalized_le_constant hn)

end LCSThreshold
