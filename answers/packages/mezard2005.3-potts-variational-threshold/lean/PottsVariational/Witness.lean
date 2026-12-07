module

public import PottsVariational.Results
public import PottsVariational.Contraction

@[expose] public section

namespace PottsVariational

open Finset
open scoped BigOperators

private theorem sum_fun_succ {n : ℕ} (f : (Fin (n+1) → Fin 2) → ℝ) :
    (∑ g, f g) = ∑ a : Fin 2, ∑ t : Fin n → Fin 2, f (Fin.cons a t) := by
  classical
  calc
    _ = ∑ p : Fin 2 × (Fin n → Fin 2), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2))
        _ _ (fun p => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private theorem sum_fun_zero (f : (Fin 0 → Fin 2) → ℝ) :
    (∑ g, f g) = f Fin.elim0 := by
  classical
  rw [Fintype.sum_unique]
  rfl

private noncomputable def fiveTrial : Trial 5 2 := rareTrial 0 (1/1000) (199/200)

private lemma log_series_bounds {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    let z := (x-1)/(x+1)
    let s := ∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1)
    2*s ≤ Real.log x ∧ Real.log x ≤ 2*(s+z^(2*n+1)/(1-z^2)) := by
  let z := (x-1)/(x+1)
  have h0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have h1 : z < 1 := by
    dsimp [z]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hrs : (1+z)/(1-z) = x := by
    have hd : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hd).mpr
    dsimp [z]
    field_simp [show x+1 ≠ 0 by linarith]
    ring
  have hl := Real.sum_range_le_log_div h0 h1 n
  have hu := Real.log_div_le_sum_range_add h0 h1 n
  rw [hrs] at hl hu
  exact ⟨by linarith, by linarith⟩

private lemma log2_enclosure : (693147180559945 : ℝ)/10^15 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147180559946 : ℝ)/10^15 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (2 : ℝ)) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hl hu ⊢
  exact ⟨by linarith, by linarith⟩

private lemma edge_two_active : (2062906734057 : ℝ) / 10^12 ≤ centeredEntropy (39601 / 15000 : ℝ) ∧
    centeredEntropy (39601 / 15000 : ℝ) ≤ (2062906734058 : ℝ) / 10^12 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (54601 / 30000 : ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [centeredEntropy]
  have hs : Real.log (54601 / 15000 : ℝ) = 1 * Real.log 2 + Real.log (54601 / 30000 : ℝ) := by
    rw [show (54601 / 15000 : ℝ) = (2 : ℝ)^1*(54601 / 30000 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hs]
  exact ⟨by linarith [log2_enclosure.1, log2_enclosure.2], by linarith [log2_enclosure.1, log2_enclosure.2]⟩

private lemma edge_one_active : (3495036 : ℝ) / 10^12 ≤ centeredEntropy (-39601 / 14985000 : ℝ) ∧
    centeredEntropy (-39601 / 14985000 : ℝ) ≤ (3495037 : ℝ) / 10^12 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (14985000 / 14945399 : ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [centeredEntropy]
  have hs : Real.log (14945399 / 14985000 : ℝ) = -Real.log (14985000 / 14945399 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [hs]
  exact ⟨by linarith, by linarith⟩

private lemma edge_inactive : (3 : ℝ) / 10^12 ≤ centeredEntropy (39601 / 14970015000 : ℝ) ∧
    centeredEntropy (39601 / 14970015000 : ℝ) ≤ (4 : ℝ) / 10^12 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (14970054601 / 14970015000 : ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [centeredEntropy]
  exact ⟨by linarith, by linarith⟩

private lemma star_three_active : (13527699048747 : ℝ) / 10^12 ≤ centeredEntropy (19760899 / 2250000 : ℝ) ∧
    centeredEntropy (19760899 / 2250000 : ℝ) ≤ (13527699048748 : ℝ) / 10^12 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (22010899 / 18000000 : ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [centeredEntropy]
  have hs : Real.log (22010899 / 2250000 : ℝ) = 3 * Real.log 2 + Real.log (22010899 / 18000000 : ℝ) := by
    rw [show (22010899 / 2250000 : ℝ) = (2 : ℝ)^3*(22010899 / 18000000 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hs]
  exact ⟨by linarith [log2_enclosure.1, log2_enclosure.2], by linarith [log2_enclosure.1, log2_enclosure.2]⟩

private lemma star_two_active : (1034953971470 : ℝ) / 10^12 ≤ centeredEntropy (1313446367 / 749250000 : ℝ) ∧
    centeredEntropy (1313446367 / 749250000 : ℝ) ≤ (1034953971471 : ℝ) / 10^12 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (2062696367 / 1498500000 : ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [centeredEntropy]
  have hs : Real.log (2062696367 / 749250000 : ℝ) = 1 * Real.log 2 + Real.log (2062696367 / 1498500000 : ℝ) := by
    rw [show (2062696367 / 749250000 : ℝ) = (2 : ℝ)^1*(2062696367 / 1498500000 : ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hs]
  exact ⟨by linarith [log2_enclosure.1, log2_enclosure.2], by linarith [log2_enclosure.1, log2_enclosure.2]⟩

private lemma star_one_active : (6196627 : ℝ) / 10^12 ≤ centeredEntropy (-7900439101 / 2245502250000 : ℝ) ∧
    centeredEntropy (-7900439101 / 2245502250000 : ℝ) ≤ (6196628 : ℝ) / 10^12 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (2245502250000 / 2237601810899 : ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [centeredEntropy]
  have hs : Real.log (2237601810899 / 2245502250000 : ℝ) = -Real.log (2245502250000 / 2237601810899 : ℝ) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [hs]
  exact ⟨by linarith, by linarith⟩

private lemma star_inactive : (13 : ℝ) / 10^12 ≤ centeredEntropy (11860539101 / 2243256747750000 : ℝ) ∧
    centeredEntropy (11860539101 / 2243256747750000 : ℝ) ≤ (14 : ℝ) / 10^12 := by
  obtain ⟨hl, hu⟩ := log_series_bounds (x := (2243268608289101 / 2243256747750000 : ℝ)) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [centeredEntropy]
  exact ⟨by linarith, by linarith⟩

theorem five_state_witness :
    let T : Trial 5 2 := rareTrial 0 (1 / 1000) (199 / 200)
    consistent T ∧ positiveAtoms T ∧
    complexity T 2 (2 / 3) ∈ Set.Ioo (-(30 : ℝ) / 10 ^ 9) (-(28 : ℝ) / 10 ^ 9) ∧
    (2 : ℝ) / 3 < 67 / 100 ∧ entropyContracts 5 2 (67 / 100) := by
  have ht := rare_trial_valid (q := 5) 0 (1 / 1000) (199 / 200)
    (by norm_num) (by norm_num) (by norm_num [Set.mem_Ioo]) (by norm_num)
  refine ⟨ht.1, ht.2, ?_, by norm_num, ?_⟩
  · change complexity fiveTrial 2 (2/3) ∈ Set.Ioo _ _
    simp only [complexity, fiveTrial, edgeOverlap, starOverlap, centered,
      sum_fun_succ, sum_fun_zero, Fin.sum_univ_succ, Set.mem_Ioo,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_zero,
      Fin.cons_zero, Fin.cons_succ, rareTrial]
    norm_num [Fin.ext_iff]
    constructor <;> linarith [
      edge_two_active.1, edge_two_active.2, edge_one_active.1, edge_one_active.2,
      edge_inactive.1, edge_inactive.2, star_three_active.1, star_three_active.2,
      star_two_active.1, star_two_active.2, star_one_active.1, star_one_active.2,
      star_inactive.1, star_inactive.2]
  · exact negative_discriminant_contracts 5 2 (67 / 100) (by norm_num) (by norm_num)
      (by norm_num [Set.mem_Ioo]) (by norm_num [curvatureDiscriminant])

end PottsVariational
