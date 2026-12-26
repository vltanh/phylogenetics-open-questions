module
public import LSHDependence.Defs

@[expose] public section
noncomputable section
open scoped BigOperators
namespace LSHDependence

lemma transition_bounds (p : ℝ) (hp : p ≤ 1 / 2) (x y : Bool) :
    p ≤ transition p x y ∧ transition p x y ≤ 1 - p := by
  by_cases h : x = y <;> simp [transition, h] <;> linarith

/-- Lemma 1: the third component cannot overcome the incident-edge odds bound. -/
theorem message_bounds (p : ℝ) (hp : p ≤ 1 / 2)
    (H : Bool → ℝ) (hH : ∀ y, 0 ≤ H y) (x : Bool) :
    p * (∑ y : Bool, H y) ≤ message p H x ∧
      message p H x ≤ (1 - p) * (∑ y : Bool, H y) := by
  constructor
  · unfold message
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (transition_bounds p hp x y).1 (hH y)
  · unfold message
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_right (transition_bounds p hp x y).2 (hH y)

/-- Theorem 2(a): arbitrary third-component likelihoods, not a fixed three-leaf example. -/
theorem dominant_leaf (pa pb pc : ℝ)
    (ha0 : 0 < pa) (ha1 : pa < 1 / 2)
    (hb0 : 0 < pb) (hb1 : pb < 1 / 2)
    (hc0 : 0 < pc) (hc1 : pc < 1 / 2)
    (hdom : pa * (1 - pb) * (1 - pc) < (1 - pa) * pb * pc)
    (H : Bool → ℝ) (hH : ∀ y, 0 ≤ H y) (hs : 0 < ∑ y : Bool, H y)
    (a b : Bool) : rootLike pa pb pc a b H (!a) < rootLike pa pb pc a b H a := by
  let S : ℝ := ∑ y : Bool, H y
  have hS : 0 < S := hs
  have hma := message_bounds pc (le_of_lt hc1) H hH a
  have hmn := message_bounds pc (le_of_lt hc1) H hH (!a)
  have htA : 0 ≤ transition pb a b :=
    le_trans (le_of_lt hb0) (transition_bounds pb (le_of_lt hb1) a b).1
  have htN : 0 ≤ transition pb (!a) b :=
    le_trans (le_of_lt hb0) (transition_bounds pb (le_of_lt hb1) (!a) b).1
  have hmA : 0 ≤ message pc H a :=
    le_trans (le_of_lt (mul_pos hc0 hs)) hma.1
  have hmN : 0 ≤ message pc H (!a) :=
    le_trans (le_of_lt (mul_pos hc0 hs)) hmn.1
  have hA : (1 - pa) * pb * pc * S ≤ rootLike pa pb pc a b H a := by
    have hpA : (1 - pa) * pb ≤ (1 - pa) * transition pb a b :=
      mul_le_mul_of_nonneg_left (transition_bounds pb (le_of_lt hb1) a b).1
        (by linarith)
    have h := mul_le_mul hpA hma.1 (by positivity : 0 ≤ pc * S)
      (mul_nonneg (by linarith) htA)
    simpa [rootLike, transition, S, mul_assoc] using h
  have hN : rootLike pa pb pc a b H (!a) ≤ pa * (1 - pb) * (1 - pc) * S := by
    have hpN : pa * transition pb (!a) b ≤ pa * (1 - pb) :=
      mul_le_mul_of_nonneg_left (transition_bounds pb (le_of_lt hb1) (!a) b).2
        (le_of_lt ha0)
    have h := mul_le_mul hpN hmn.2 hmN (mul_nonneg (le_of_lt ha0) (by linarith))
    have hneq : (!a) ≠ a := by cases a <;> decide
    simpa [rootLike, transition, hneq, S, mul_assoc] using h
  exact lt_of_le_of_lt hN (lt_of_lt_of_le (mul_lt_mul_of_pos_right hdom hS) hA)

/-- The sharp adverse pattern for arbitrary nonnegative descendant likelihood vectors. -/
theorem extreme_likelihoods (pa pb pc : ℝ) (a : Bool) :
    rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) a =
      (1-pa)*pb*pc ∧
    rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) (!a) =
      pa*(1-pb)*(1-pc) := by
  cases a <;> simp [rootLike, message, transition, Fintype.sum_bool]

/-- The copying threshold is necessary and sufficient for uniform strict dominance
    over all nonnegative nonzero third-component likelihood vectors. -/
theorem dominance_iff (pa pb pc : ℝ)
    (ha0 : 0 < pa) (ha1 : pa < 1/2) (hb0 : 0 < pb) (hb1 : pb < 1/2)
    (hc0 : 0 < pc) (hc1 : pc < 1/2) (a : Bool) :
    (∀ (b : Bool) (H : Bool → ℝ), (∀ y, 0 ≤ H y) →
      0 < (∑ y : Bool, H y) →
      rootLike pa pb pc a b H (!a) < rootLike pa pb pc a b H a) ↔
    pa*(1-pb)*(1-pc) < (1-pa)*pb*pc := by
  constructor
  · intro h
    let H : Bool → ℝ := fun y => if y = (!a) then 1 else 0
    have hH : ∀ y, 0 ≤ H y := by intro y; simp only [H]; split <;> norm_num
    have hs : 0 < (∑ y : Bool, H y) := by cases a <;> simp [H, Fintype.sum_bool]
    have hx := h (!a) H hH hs
    have he := extreme_likelihoods pa pb pc a
    change rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) (!a) <
      rootLike pa pb pc a (!a) (fun y => if y = (!a) then 1 else 0) a at hx
    rw [he.1, he.2] at hx
    exact hx
  · intro hdom b H hH hs
    exact dominant_leaf pa pb pc ha0 ha1 hb0 hb1 hc0 hc1 hdom H hH hs a b

/-- The finite flip law is normalized. -/
theorem mass_total (p1 p2 pb pq : ℝ) : (∑ z : Outcome, mass p1 p2 pb pq z) = 1 := by
  simp [mass, bitMass, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

/-- Nonnegativity of every atom of the actual finite flip law. -/
theorem mass_nonnegative (p1 p2 pb pq : ℝ)
    (h1 : 0 ≤ p1 ∧ p1 ≤ 1) (h2 : 0 ≤ p2 ∧ p2 ≤ 1)
    (hb : 0 ≤ pb ∧ pb ≤ 1) (hq : 0 ≤ pq ∧ pq ≤ 1) (z : Outcome) :
    0 ≤ mass p1 p2 pb pq z := by
  have bit_nonneg (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (b : Bool) : 0 ≤ bitMass p b := by
    cases b <;> simp [bitMass] <;> linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (bit_nonneg p1 h1 z.2.1)) (bit_nonneg p2 h2 z.2.2.1))
    (bit_nonneg pb hb z.2.2.2.1)) (bit_nonneg pq hq z.2.2.2.2)

/-- Theorem 2(b): correlations obtained by summing all 32 root-and-flip outcomes. -/
theorem actual_correlations (p1 p2 pb pq : ℝ) :
    expectation p1 p2 pb pq (fun z => stateA z * stateQ z) = (1 - 2*p2)*(1 - 2*pq) ∧
    expectation p1 p2 pb pq (fun z => stateB z * stateQ z) =
      (1 - 2*pb)*(1 - 2*p1)*(1 - 2*pq) ∧
    expectation p1 p2 pb pq (fun z => stateA z * stateB z) =
      (1 - 2*pb)*(1 - 2*p1)*(1 - 2*p2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [expectation, mass, bitMass, stateA, stateB, stateQ, spin,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

lemma decay_add (a b : ℝ) : decay (a + b) = decay a * decay b := by
  unfold decay
  rw [mul_add, Real.exp_add]

lemma corrDistance_decay (d : ℝ) : corrDistance (decay d) = d := by
  simp [corrDistance, decay, Real.log_exp] <;> ring

/-- The finite CFN law gives exactly the additive distances used in the obstruction. -/
theorem actual_path_distances (s t b p : ℝ) :
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateA z * stateQ z)) = t + p ∧
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateB z * stateQ z)) = b + s + p ∧
    corrDistance (expectation (flipProb s) (flipProb t) (flipProb b) (flipProb p)
      (fun z => stateA z * stateB z)) = b + s + t := by
  have h := actual_correlations (flipProb s) (flipProb t) (flipProb b) (flipProb p)
  have hc (x : ℝ) : 1 - 2 * flipProb x = decay x := by unfold flipProb; ring
  rw [h.1, h.2.1, h.2.2]
  simpa only [hc, ← decay_add, corrDistance_decay] using
    (show t+p=t+p ∧ b+s+p=b+s+p ∧ b+s+t=b+s+t from ⟨rfl,rfl,rfl⟩)

/-- Theorem 2(c): once the root copies a, the wrong adjacent leaf edge strictly wins. -/
theorem strict_wrong_edge (s t b p : ℝ) (ht : 0 < t) :
    oldScore (t + p) (b + s + p) (b + s + t) = p ∧
    oldScore (t + p) (t + p) 0 = t + p ∧
    oldScore (t + p) (b + s + p) (b + s + t) < oldScore (t + p) (t + p) 0 := by
  unfold oldScore
  constructor
  · ring
  constructor
  · ring
  · linarith

/-- A rational point strictly inside the copying region, with all edge flips below 1/8. -/
theorem rational_copying_example :
    (199/20000 : ℝ) * (1 - 1/10) * (1 - 1/10) <
      (1 - 199/20000) * (1/10) * (1/10) ∧
    (1/200 : ℝ) + 1/200 - 2*(1/200)*(1/200) = 199/20000 := by
  norm_num

end LSHDependence
