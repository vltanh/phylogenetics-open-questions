module

public import GDLCollision.Denominator

@[expose] public section
open scoped BigOperators
namespace GDLCollision

theorem geometric_remainder_bound (f : ℕ → ℝ) {C w : ℝ} (hC : 0 ≤ C)
    (hw : 0 ≤ w) (hw1 : w < 1) (hf0 : ∀ m, 0 ≤ f m) (hf : ∀ m, f m ≤ C*w^m)
    (M : ℕ) :
    0 ≤ (∑' m : ℕ, f m)-(∑ m ∈ Finset.range M, f m) ∧
    (∑' m : ℕ, f m)-(∑ m ∈ Finset.range M, f m) ≤ C*w^M/(1-w) := by
  have hs := Summable.of_nonneg_of_le hf0 hf ((summable_geometric_of_lt_one hw hw1).mul_left C)
  have hst : Summable (fun n : ℕ => f (n+M)) := (summable_nat_add_iff M).mpr hs
  have hG : HasSum (fun n : ℕ => (C*w^M)*w^n) (C*w^M/(1-w)) := by
    convert (hasSum_geometric_of_lt_one hw hw1).mul_left (C*w^M) using 1
    simp only [div_eq_mul_inv]
  have hb : ∀ n : ℕ, f (n+M) ≤ (C*w^M)*w^n := by
    intro n
    calc
      _ ≤ C*w^(n+M) := hf (n+M)
      _ = _ := by rw [pow_add]; ring1
  have htail := Summable.tsum_le_tsum hb hst hG.summable
  rw [hG.tsum_eq] at htail
  have heq : (∑' m : ℕ, f m)-(∑ m ∈ Finset.range M, f m) = ∑' n : ℕ, f (n+M) := by
    have h := hs.sum_add_tsum_nat_add M
    linarith
  rw [heq]
  exact ⟨tsum_nonneg (fun n => hf0 (n+M)), htail⟩

noncomputable def partialCollision (a p q c rA rB : ℝ) (M : ℕ) : ℝ :=
  (∑ m ∈ Finset.range M, leafWeight rA rB (m+1)*collisionMass a p q c (m+1)) /
    survivalDenominator a p q c rA rB

theorem conditionalCollision_tail {a p q c rA rB : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hp : 0 ≤ p) (hp1 : p < 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hc1 : c < 1) (hA : 0 ≤ rA) (hA1 : rA < 1)
    (hB : 0 ≤ rB) (hB1 : rB < 1) (M : ℕ) :
    0 ≤ conditionalCollision a p q c rA rB-partialCollision a p q c rA rB M ∧
    conditionalCollision a p q c rA rB-partialCollision a p q c rA rB M ≤
      ((1-a)*positiveTailMass a p q)*(effectiveTail a p q)^M /
        ((1-effectiveTail a p q)*survivalDenominator a p q c rA rB) := by
  have hZ := survivalDenominator_pos ha ha1 hp hp1 hq hq1 hc hc1 hA hA1 hB hB1
  have hb := collisionTerm_bounds ha ha1 hp hp1.le hq hq1.le hc hc1.le hA hA1.le hB hB1.le
  have ht := geometric_remainder_bound
    (fun m : ℕ => leafWeight rA rB (m+1)*collisionMass a p q c (m+1))
    (mul_nonneg (sub_nonneg.mpr ha1.le) (positiveTailMass_nonneg hp1.le hq1.le))
    (effectiveTail_nonneg ha ha1 hp1.le hq hq1.le) (effectiveTail_lt_one ha ha1 hp1.le hq1)
    (fun m => (hb m).1) (fun m => (hb m).2) M
  unfold conditionalCollision partialCollision
  simp only [← sub_div]
  constructor
  · exact div_nonneg ht.1 hZ.le
  · calc
      _ ≤ (((1-a)*positiveTailMass a p q)*(effectiveTail a p q)^M /
          (1-effectiveTail a p q)) / survivalDenominator a p q c rA rB :=
        div_le_div_of_nonneg_right ht.2 hZ.le
      _ = _ := by rw [div_div]

end GDLCollision
