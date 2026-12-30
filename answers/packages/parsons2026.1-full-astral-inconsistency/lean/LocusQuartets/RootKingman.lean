module

public import LocusQuartets.RootFirst
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace LocusQuartets.Root

open scoped Classical

/-- Sum a test of the completed tree over possible rankings above a forest. -/
def weighted (m : ℕ) (F : Finset Tree) (f : Tree → ℝ) : ℝ :=
  ∑ t ∈ (shapes (size m - 1) m).toFinset, (completions F t : ℝ) * f t

theorem weighted_initial (m : ℕ) (f : Tree → ℝ) :
    weighted m (initial m) f =
      ((histories (size m - 1) m).map (fun t => (t.1 : ℝ) * f t.2)).sum := by
  rw [weighted, List.sum_toFinset _ (shapes_nodup _ _), shapes, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, completions_initial ht]

theorem weighted_singleton {m : ℕ} {u : Tree} (h : u.On m) (f : Tree → ℝ) :
    weighted m {u} f = f u := by
  have hmem := List.mem_toFinset.mpr (shapes_iff.mpr h)
  rw [weighted, Finset.sum_eq_single_of_mem u hmem]
  · have hd : u ∈ ({u} : Finset Tree) := Finset.mem_singleton_self _
    rw [completions, ite_eq_left (Finset.singleton_subset_iff.mpr u.root_mem),
      ways_done hd, Nat.cast_one, one_mul]
  · intro t ht hne
    have hon := shapes_iff.mp (List.mem_toFinset.mp ht)
    have hn : u ∉ t.nodes := by
      intro hu
      apply hne
      exact Tree.eq_of_node_le hu (Nat.le_of_succ_le_succ
        (le_of_eq (hon.merger_count.trans h.merger_count.symm)))
    simp [completions, hn]

theorem weighted_step {F : Finset Tree} (hf : Forest F) (hc : 2 ≤ F.card)
    (m : ℕ) (f : Tree → ℝ) :
    ∑ p ∈ F.offDiag, weighted m (step F p.1 p.2) f = 2 * weighted m F f := by
  unfold weighted
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hon := shapes_iff.mp (List.mem_toFinset.mp ht)
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_completions hf hon hc, Nat.cast_mul,
    Nat.cast_ofNat, mul_assoc]

/-- Probability of an unordered ranked history with this many mergers. -/
def rankMass : ℕ → ℝ
  | 0 => 1
  | d+1 => rankMass d * 2 / (((d+2)*(d+2)-(d+2) : ℕ) : ℝ)

theorem pairEval_weighted (f : Tree → ℝ) {F : Finset Tree} {m : ℕ}
    (hf : Forest F) (hu : cover F = lineages m) (d : ℕ) (hc : F.card = d+1) :
    pairEval f (d+1) F = rankMass d * weighted m F f := by
  induction d generalizing F with
  | zero =>
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hc
    rw [cover, Finset.singleton_biUnion] at hu
    have ht := hf.valid u (Finset.mem_singleton_self _)
    rw [lineages.injective hu] at ht
    rw [pairEval, rankMass, weighted_singleton ht, one_mul, Finset.sum_singleton]
  | succ d ih =>
    have step_eq : ∀ p ∈ F.offDiag,
        pairEval f (d+1) (step F p.1 p.2) = rankMass d * weighted m (step F p.1 p.2) f :=
      fun p hp => ih (hf.step hp) ((cover_step hp).trans hu)
        (Nat.succ.inj ((step_card hf hp).trans hc))
    rw [pairEval, Finset.sum_congr rfl step_eq, ← Finset.mul_sum,
      weighted_step hf (by omega), Finset.offDiag_card, hc, rankMass]
    ring

theorem pairEval_one {F : Finset Tree} (hf : Forest F) (d : ℕ) (hc : F.card = d+1) :
    pairEval (fun _ => 1) (d+1) F = 1 := by
  induction d generalizing F with
  | zero => rw [pairEval, Finset.sum_const, hc, Nat.zero_add, nsmul_eq_mul, Nat.cast_one, one_mul]
  | succ d ih =>
    have step_eq : ∀ p ∈ F.offDiag,
        pairEval (fun _ => 1) (d+1) (step F p.1 p.2) = 1 :=
      fun p hp => ih (hf.step hp) (Nat.succ.inj ((step_card hf hp).trans hc))
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < F.card by omega)
    have hn : F.offDiag.Nonempty := ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩⟩
    rw [pairEval, Finset.sum_congr rfl step_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne')]

theorem rankMass_count (m : ℕ) (hm : 0 < m) : rankMass (size m - 1) * count m = 1 := by
  have hs : 0 < size m := by
    rw [← lineages_card, Finset.card_pos, lineages_nonempty]
    exact hm
  have hc : (initial m).card = size m - 1 + 1 := by rw [initial_card]; omega
  have h := pairEval_one (initial_forest m) _ hc
  rw [pairEval_weighted _ (initial_forest m) (cover_initial m) _ hc, weighted_initial] at h
  simpa only [count, Nat.cast_list_sum, List.map_map, Function.comp_def, mul_one] using h

/-- The uniform successive-pair process has the same expectation as the
interleaving-weighted split enumeration, for every test of the final tree. -/
theorem pairEval_initial (f : Tree → ℝ) (m : ℕ) (hm : 0 < m) :
    pairEval f (size m) (initial m) =
      ((histories (size m - 1) m).map (fun t => (t.1 : ℝ) * f t.2)).sum / count m := by
  have hs : 0 < size m := by
    rw [← lineages_card, Finset.card_pos, lineages_nonempty]
    exact hm
  have hc : (initial m).card = size m - 1 + 1 := by rw [initial_card]; omega
  have h := pairEval_weighted f (initial_forest m) (cover_initial m) _ hc
  rw [Nat.sub_add_cancel hs, weighted_initial] at h
  rw [h, eq_div_iff (right_ne_zero_of_mul_eq_one (rankMass_count m hm)), mul_right_comm,
    rankMass_count m hm, one_mul]

private theorem pair_factor (n : ℕ) :
    n * n - n = 2 * n.choose 2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one, Nat.sub_mul, Nat.one_mul] at h
  exact h

theorem rankMass_product (d : ℕ) :
    rankMass d * ((∏ i ∈ Finset.range d, (i+2).choose 2 : ℕ) : ℝ) = 1 := by
  induction d with
  | zero => simp [rankMass]
  | succ d ih =>
    have hp : (((d+2)*(d+2)-(d+2) : ℕ) : ℝ) ≠ 0 := by
      rw [pair_factor, Nat.cast_ne_zero]
      exact (Nat.mul_pos (by decide) (Nat.choose_pos (by omega))).ne'
    rw [rankMass, Finset.prod_range_succ, Nat.cast_mul, div_mul_eq_mul_div, div_eq_iff hp,
      pair_factor, Nat.cast_mul, Nat.cast_ofNat, one_mul]
    rw [← mul_assoc, mul_right_comm (rankMass d), ih, one_mul]

/-- Every rank with i+2 current trees has exactly (i+2 choose 2)
possible unordered mergers. -/
theorem count_product (m : ℕ) (hm : 0 < m) :
    count m = ∏ i ∈ Finset.range (size m - 1), (i+2).choose 2 := by
  apply Nat.cast_injective (R := ℝ)
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (rankMass_count m hm))
  rw [rankMass_count m hm, rankMass_product]

theorem count_pos {m : ℕ} (hm : 0 < m) : 0 < count m :=
  Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (right_ne_zero_of_mul_eq_one (rankMass_count m hm)))

end LocusQuartets.Root
