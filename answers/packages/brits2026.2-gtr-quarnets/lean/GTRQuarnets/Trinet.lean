module

public import GTRQuarnets.Arms
public import GTRQuarnets.Basis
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

/-- The order of the entries is first parent, second parent, hybrid. -/
theorem normalized_pairs (h : stationaryBasis pi phi) (p : Triangle d) :
    UnitPairs (p.norm (productMoment pi phi)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [Triangle.norm, productMoment_zero h, p.Z0, mul_one]
    split
    · next e =>
        subst j
        rw [p.UV, ← add_mul, p.weights, one_mul, one_mul, div_self (p.f_pos i).ne']
    · simp
  · intro i k
    rw [Triangle.norm, productMoment_cycle, productMoment_zero h, p.hf0, p.V0]
    by_cases e : i = k
    · subst k
      simp only [ite_true, mul_one, one_mul, p.UZ]
      exact div_self (p.m_pos i).ne'
    · simp [e, Ne.symm e]
  · intro j k
    rw [Triangle.norm, productMoment_cycle, productMoment_cycle,
      productMoment_zero h, p.hf0, p.U0]
    split
    · next e =>
        subst k
        simp only [mul_one, one_mul, p.VZ]
        exact div_self (p.n_pos j).ne'
    · simp

theorem Triangle.norm_repeated (p : Triangle d) (C : Trinet d) (i k : Mode d) :
    p.norm C i i k = C i i k * p.ratio k := by
  unfold norm ratio
  rw [p.UV, ← add_mul]
  have hf := p.f_pos i
  have hz := p.Z_pos k
  field_simp

theorem triangle_product_gap {x y z a b : ℝ} (hz : 0 < z)
    (hx' : x < 1) (hy' : y < 1) (hzx : z ≤ x) (hzy : z ≤ y)
    (ha : 0 < a) (hb : 0 < b) :
    (a * y + b * x) * (a * x + b * y) < x * y * ((a + b * z) * (a * z + b) / z) := by
  have h₁ := sub_pos.mpr (lt_of_lt_of_le (mul_lt_of_lt_one_right hz hy') hzx)
  have h₂ := sub_pos.mpr (lt_of_lt_of_le (mul_lt_of_lt_one_right hz hx') hzy)
  have h₃ := mul_pos (mul_pos ha hb) (mul_pos h₁ h₂)
  rw [← mul_div_assoc, lt_div_iff₀ hz]
  linarith only [h₃]

theorem Triangle.norm_gap (p : Triangle d) {i j k : Mode d} (hi : i ≠ 0) (hj : j ≠ 0)
    (hki : p.f k ≤ p.f i) (hkj : p.f k ≤ p.f j) (hc : productMoment pi phi i j k ≠ 0) :
    p.norm (productMoment pi phi) i j k * p.norm (productMoment pi phi) j i k <
      productMoment pi phi i j k ^ 2 := by
  unfold Triangle.norm
  rw [productMoment_swap pi phi j i k, div_mul_div_comm]
  have a := p.U_pos i
  have b := p.V_pos j
  have c := p.U_pos j
  have e := p.V_pos i
  have f := p.Z_pos k
  apply (div_lt_iff₀ (by positivity)).2
  have ht := triangle_product_gap (p.f_pos k) (p.hf i hi).2
    (p.hf j hj).2 hki hkj (p.hA k) (p.hB k)
  have hh : p.U i * p.V j * p.Z k * (p.U j * p.V i * p.Z k) =
      p.f i * p.f j * (p.m k * p.n k / p.f k) := by
    rw [← p.Z_sq, ← p.UV i, ← p.UV j]
    ring
  rw [hh]
  unfold Triangle.m Triangle.n leftPair rightPair
  convert mul_lt_mul_of_pos_left ht (sq_pos_of_ne_zero hc) using 1
  ring

theorem choose_hybrid (f : Spectrum d) (i j k : Mode d) :
    (f k ≤ f i ∧ f k ≤ f j) ∨ (f i ≤ f j ∧ f i ≤ f k) ∨ (f j ≤ f k ∧ f j ≤ f i) := by
  rcases le_total (f i) (f j) with h | h
  · rcases le_total (f i) (f k) with a | a
    · exact .inr (.inl ⟨h, a⟩)
    · exact .inl ⟨a, a.trans h⟩
  · rcases le_total (f j) (f k) with a | a
    · exact .inr (.inr ⟨a, h⟩)
    · exact .inl ⟨a.trans h, a⟩

theorem Triangle.cyclic_gap (p : Triangle d) (cycle : Cyclic (p.norm (productMoment pi phi)))
    {i j k : Mode d} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (hc : productMoment pi phi i j k ≠ 0) :
    p.norm (productMoment pi phi) i j k * p.norm (productMoment pi phi) j i k <
      productMoment pi phi i j k ^ 2 := by
  rcases choose_hybrid p.f i j k with h | h | h
  · exact p.norm_gap hi hj h.1 h.2 hc
  · rw [cycle i j k, cycle k i j, cycle j i k,
      productMoment_cycle pi phi i j k, productMoment_cycle pi phi k i j]
    rw [productMoment_cycle pi phi i j k, productMoment_cycle pi phi k i j] at hc
    exact p.norm_gap hj hk h.1 h.2 hc
  · rw [cycle i j k, cycle j i k, cycle k j i, productMoment_cycle pi phi i j k]
    rw [productMoment_cycle pi phi i j k] at hc
    exact p.norm_gap hk hi h.1 h.2 hc

theorem triangle_not_star (hd : 2 ≤ d) (h : stationaryBasis pi phi) (p : Triangle d) :
    p.norm (productMoment pi phi) ≠ productMoment pi phi := by
  intro e
  have cyc : Cyclic (p.norm (productMoment pi phi)) := by
    rw [e]
    exact productMoment_cycle pi phi
  obtain ⟨i, j, k, hi, hj, hk, hne⟩ := nonconstant_structure_coefficient hd pi phi h
  have gap := p.cyclic_gap cyc hi hj hk hne
  rw [e, productMoment_swap pi phi j i k, sq] at gap
  exact lt_irrefl _ gap

theorem active_trinet_fails_star {X : Type} [Fintype X] {d : ℕ}
    (hd : 2 ≤ d) (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (hpi : stationaryBasis pi phi) (f A B : Spectrum d)
    (hf0 : f 0 = 1)
    (hf : ∀ h : Fin (d + 1), h ≠ 0 → 0 < f h ∧ f h < 1)
    (hA : ∀ h : Fin (d + 1), 0 < A h) (hB : ∀ h : Fin (d + 1), 0 < B h)
    (hweight : A 0 + B 0 = 1) :
    ∃ i j k : Fin (d + 1), trinetCoefficient pi phi f A B i j k ≠
      productMoment pi phi i j k * parentLeft f A B i *
        parentRight f A B j * hybridArm f A B k := by
  let p : Triangle d := ⟨f, A, B, hf0, hf, hA, hB, hweight⟩
  by_contra hn
  apply triangle_not_star hd hpi p
  funext i j k
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (p.U_pos i).ne' (p.V_pos j).ne')
    (p.Z_pos k).ne')).2
  rw [← mul_assoc, ← mul_assoc]
  by_contra hc
  exact hn ⟨i, j, k, hc⟩

end GTRQuarnets
