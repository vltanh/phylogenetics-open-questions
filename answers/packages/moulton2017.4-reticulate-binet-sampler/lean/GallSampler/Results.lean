module
public import GallSampler.Defs
@[expose] public noncomputable section
namespace GallSampler

/-- A uniform draw on a finite presentation type is uniform after identifying equally sized fibers. -/
theorem uniform_quotient {D C : Type} [Fintype D] [Fintype C] [Nonempty C]
    (f : D → C) (m : ℕ) (hm : 0 < m)
    (hf : ∀ c, Nat.card {d : D // f d = c} = m) (c : C) :
    (Nat.card {d : D // f d = c} : ℚ) / Fintype.card D = 1 / (Fintype.card C : ℚ) := by
  classical
  have hfintype (x : C) : Fintype.card {d : D // f d = x} = m := by
    rw [← Nat.card_eq_fintype_card]
    exact hf x
  have total : Fintype.card D = Fintype.card C * m := calc
    _ = Fintype.card (Σ x : C, {d : D // f d = x}) :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = _ := by simp [Fintype.card_sigma, hfintype]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc' : (Fintype.card C : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card C).ne'
  rw [hf c, total, Nat.cast_mul]
  field_simp

theorem Trace.count_pos (t : Trace) : 0 < t.count := by
  cases t with
  | atom => decide
  | join z c m left right => exact z.property

/-- The production probabilities telescope to the reciprocal of the trace's count. -/
theorem trace_uniform (t : Trace) : t.prob = 1 / (t.count : ℚ) := by
  induction t with
  | atom => simp [Trace.prob, Trace.count]
  | join z c m left right hleft hright =>
    have hz : ((z : ℕ) : ℚ) ≠ 0 := by exact_mod_cast z.property.ne'
    have hc : ((c : ℕ) : ℚ) ≠ 0 := by exact_mod_cast c.property.ne'
    have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.property.ne'
    have hl : (left.count : ℚ) ≠ 0 := by exact_mod_cast left.count_pos.ne'
    have hr : (right.count : ℚ) ≠ 0 := by exact_mod_cast right.count_pos.ne'
    simp only [Trace.prob, hleft, hright]
    change _ = 1 / ((z : ℕ) : ℚ)
    field_simp

/-- A positive-size stratum has the prescribed mixture mass. -/
theorem stratum_mass_of_count {A : Counts} (n : ℕ)
    (weight : ℕ × ℕ → ℕ) (support : Finset (ℕ × ℕ)) (s : ℕ × ℕ)
    (hs : s ∈ support) (hcount : 0 < A n s.1 s.2) (hweight : 0 < weight s) :
    (A n s.1 s.2 : ℚ) * pointMass A n weight support s =
      (weight s : ℚ) / (∑ t ∈ support, weight t : ℕ) := by
  have hsum : 0 < ∑ t ∈ support, weight t :=
    hweight.trans_le (Finset.single_le_sum (fun t _ => Nat.zero_le (weight t)) hs)
  have hsum' : ((∑ t ∈ support, weight t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hsum.ne'
  have hcount' : (A n s.1 s.2 : ℚ) ≠ 0 := by exact_mod_cast hcount.ne'
  simp only [pointMass, hs, ite_true]
  field_simp

end GallSampler
