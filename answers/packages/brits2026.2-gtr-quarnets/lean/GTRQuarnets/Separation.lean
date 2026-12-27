module

public import GTRQuarnets.Contract
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X : Type} [Fintype X] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem Triangle.side_pairs (p : Triangle d) (h : stationaryBasis pi phi) (late : Bool) :
    UnitPairs (p.side (productMoment pi phi) late) := by
  have hp := normalized_pairs h p
  cases late <;> unfold UnitPairs <;> simp only [side, Bool.false_eq_true, ↓reduceIte]
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [hp.2.2, eq_comm]
    · intro i k
      simp only [hp.2.1, eq_comm]
    · intro j k
      simp only [hp.1, eq_comm]
  · refine ⟨hp.2.2, ?_, ?_⟩
    · intro i k
      simp only [hp.1, eq_comm]
    · intro j k
      simp only [hp.2.1, eq_comm]

theorem Triangle.side_reverse (p : Triangle d) (C : Trinet d) (late : Bool) :
    reverseLeaves (p.side C late) = p.side C (!late) := by
  cases late <;> rfl

theorem Triangle.ratios_separated (p q : Triangle d) (pb : p.bounded)
    {i : Mode d} (hi : i ≠ 0) {b : ℝ} (hb : b ≤ 1)
    (tie : p.Z i * b * q.U i = 1) : p.ratio i < q.ratio i := by
  apply lt_of_le_of_lt _ (q.U_lt i hi)
  apply (div_le_iff₀ (p.Z_pos i)).2
  calc
    p.A i + p.B i ≤ 1 := pb i
    _ = p.Z i * b * q.U i := tie.symm
    _ ≤ p.Z i * 1 * q.U i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (p.Z_pos i).le) (q.U_pos i).le
    _ = q.U i * p.Z i := by ring

theorem two_parents_untied (p q : Triangle d) {i : Mode d} (hi : i ≠ 0) {b : ℝ}
    (hb : b ≤ 1) : p.U i * b * q.U i < 1 := by
  have hp := (p.U_lt i hi).trans (p.ratio_lt i hi)
  have hq := (q.U_lt i hi).trans (q.ratio_lt i hi)
  calc
    p.U i * b * q.U i ≤ p.U i * 1 * q.U i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (p.U_pos i).le) (q.U_pos i).le
    _ < 1 := by rw [mul_one]; exact (mul_lt_of_lt_one_right (p.U_pos i) hq).trans hp

theorem crossing_repeated (C : Trinet d) (p q : Triangle d) (late : Bool)
    (hp : UnitPairs (p.norm C)) (hq : UnitPairs (q.side C late))
    (cross : Across (join (p.norm C) (q.side C late))) (i k : Mode d) :
    C i i k * p.ratio k = C i i k * q.ratio k := by
  rw [← p.norm_repeated, ← q.norm_repeated]
  cases late
  · exact (Across.right_first hp hq cross i i k).symm
  · exact (Across.right_second hp hq cross i i k).symm

theorem crossing_forces_flat (h : stationaryBasis pi phi) (p q : Triangle d)
    (g : ∀ k, k ≠ 0 → p.ratio k < q.ratio k) (late : Bool)
    (cross : Across (join (p.norm (productMoment pi phi)) (q.side (productMoment pi phi) late))) :
    NoRepeated (productMoment pi phi) := by
  intro i k _ hk
  have eq := crossing_repeated _ p q late (normalized_pairs h p) (q.side_pairs h late) cross i k
  by_contra hn
  exact (g k hk).ne (mul_left_cancel₀ hn eq)

theorem flat_diagonal (h : stationaryBasis pi phi) (p : Triangle d) {R : Trinet d}
    (hR : UnitPairs R) (flat : NoRepeated (productMoment pi phi)) (i j : Mode d)
    (hi : i ≠ 0) :
    ∑ a, p.norm (productMoment pi phi) i i a * R j j a = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [(normalized_pairs h p).1, hR.1]
  · intro a _ ha
    rw [p.norm_repeated, flat i a hi ha, zero_mul, zero_mul]
  · simp

theorem flat_strict (h : stationaryBasis pi phi) (p : Triangle d)
    (flat : NoRepeated (productMoment pi phi)) (cyc : Cyclic (p.norm (productMoment pi phi)))
    (i j : Mode d) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    ∑ a, p.norm (productMoment pi phi) j i a * p.norm (productMoment pi phi) i j a < 1 := by
  have eq := flat_product_norm h flat hi hj
  have small : ∀ a, productMoment pi phi i j a ≠ 0 →
      p.norm (productMoment pi phi) j i a * p.norm (productMoment pi phi) i j a <
        productMoment pi phi i j a ^ 2 := by
    intro a ha
    have hn : a ≠ 0 := by
      intro e
      subst a
      simp [productMoment_zero h, hij] at ha
    rw [mul_comm]
    exact p.cyclic_gap cyc hi hj hn ha
  rw [← eq]
  apply Finset.sum_lt_sum
  · intro a _
    by_cases ha : productMoment pi phi i j a = 0
    · simp [Triangle.norm, ha]
    · exact (small a ha).le
  · have ne : ∃ a, productMoment pi phi i j a ≠ 0 := by
      by_contra! ha
      simp [ha] at eq
    obtain ⟨a, ha⟩ := ne
    exact ⟨a, Finset.mem_univ a, small a ha⟩

theorem flat_no_crossing (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p : Triangle d) {R : Trinet d} (hR : UnitPairs R)
    (flat : NoRepeated (productMoment pi phi)) :
    ¬ Across (join (p.norm (productMoment pi phi)) R) := by
  intro cross
  obtain ⟨i, j, hi, hj, hij⟩ := distinct_modes hd
  have hp := normalized_pairs h p
  have small := flat_strict h p flat (Across.cycle hp hR cross) i j hi hj hij
  rw [← Across.diagonal hp hR cross, flat_diagonal h p hR flat i j hi] at small
  exact lt_irrefl _ small

theorem no_crossing (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p q : Triangle d) (pb : p.bounded) (late : Bool) (b : Spectrum d)
    (hb : ∀ k, b k ≤ 1) (tie : ∀ k, p.Z k * b k * q.U k = 1) :
    ¬ Across (join (p.norm (productMoment pi phi)) (q.side (productMoment pi phi) late)) := by
  intro cross
  have gap : ∀ k, k ≠ 0 → p.ratio k < q.ratio k :=
    fun k hk => p.ratios_separated q pb hk (hb k) (tie k)
  have flat := crossing_forces_flat h p q gap late cross
  exact flat_no_crossing hd h p (q.side_pairs h late) flat cross

theorem double_triangle_separation (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    (p q : Triangle d) (pb : p.bounded) (late : Bool) (b : Spectrum d)
    (hb : ∀ k, b k ≤ 1) (tie : ∀ k, p.Z k * b k * q.U k = 1) :
    let T := join (p.norm (productMoment pi phi)) (q.side (productMoment pi phi) late)
    ¬ Across T ∧ ¬ Across (fun i j k l => T i j l k) := by
  dsimp only
  constructor
  · exact no_crossing hd h p q pb late b hb tie
  · rw [← join_reverse, Triangle.side_reverse]
    exact no_crossing hd h p q pb (!late) b hb tie

end GTRQuarnets
