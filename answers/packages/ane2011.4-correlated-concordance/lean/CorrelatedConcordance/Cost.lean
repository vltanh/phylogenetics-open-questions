import CorrelatedConcordance.Positive

set_option autoImplicit false

namespace CorrelatedConcordance

theorem padd_length (p q : List ℝ) : (padd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [padd]
  | cons a p ih =>
      cases q with
      | nil => simp [padd]
      | cons b q =>
          simp only [padd, List.length_cons, ih]
          omega

theorem choicePoly_length (fs : List Factor) :
    (choicePoly fs).length = fs.length + 1 := by
  induction fs with
  | nil => simp [choicePoly]
  | cons f fs ih =>
      rcases f with ⟨a, b⟩
      simp only [choicePoly, padd_length, scale, List.length_map,
        List.length_cons, ih]
      omega

theorem tiltAt_length (p : List ℝ) (t : ℕ → ℝ) (n : ℕ) :
    (tiltAt p t n).length = p.length := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih => simp [tiltAt, ih]

theorem pmul_length (p q : List ℝ) (hp : p ≠ []) (hq : q ≠ []) :
    (pmul p q).length = p.length + q.length - 1 := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a p ih =>
      have hql : 0 < q.length := List.length_pos_iff.mpr hq
      cases p with
      | nil =>
          simp only [pmul, padd_length, scale, List.length_map, List.length_cons,
            List.length_nil]
          omega
      | cons b p =>
          have hi := ih (by simp)
          rw [pmul, padd_length]
          simp only [scale, List.length_map, List.length_cons, hi]
          omega

theorem compiled_length (bs : List Block) :
    (compiled bs).length = (degrees bs).sum + 1 := by
  induction bs with
  | nil => simp [compiled, degrees]
  | cons b bs ih =>
      have ht : tilt (choicePoly b.factors) (rising b.alpha) ≠ [] := by
        intro he
        have hl := congrArg List.length he
        simp [tilt, tiltAt_length, choicePoly_length] at hl
      have hc : compiled bs ≠ [] := by
        intro he
        rw [he] at ih
        simp at ih
      rw [compiled, pmul_length _ _ ht hc]
      simp only [tilt, tiltAt_length, choicePoly_length, ih, degrees,
        List.map_cons, List.sum_cons]
      omega

theorem pmul_ops_bound (p q : List ℝ) : pmulOps p q ≤ 2 * p.length * q.length := by
  induction p with
  | nil => simp [pmulOps]
  | cons a p ih =>
      have hm := Nat.min_le_left q.length (1 + (pmul p q).length)
      simp only [pmulOps, List.length_cons]
      nlinarith

theorem choice_ops_bound (fs : List Factor) :
    choiceOps fs ≤ 3 * fs.length * (fs.length + 1) := by
  induction fs with
  | nil => simp [choiceOps]
  | cons f fs ih =>
      simp only [choiceOps, choicePoly_length, List.length_cons]
      nlinarith

theorem compiled_ops_bound (bs : List Block) :
    compiledOps bs ≤ 8 * (((degrees bs).map (· + 1)).sum)^2 := by
  induction bs with
  | nil => simp [compiledOps, degrees]
  | cons b bs ih =>
      have hc := choice_ops_bound b.factors
      have hm := pmul_ops_bound (tilt (choicePoly b.factors) (rising b.alpha)) (compiled bs)
      rw [show (tilt (choicePoly b.factors) (rising b.alpha)).length =
          b.factors.length + 1 by simp [tilt, tiltAt_length, choicePoly_length],
        compiled_length] at hm
      have hs : (degrees bs).sum ≤ (((degrees bs).map (· + 1)).sum) := by
        rw [size_identity]
        omega
      let n := b.factors.length
      let S := ((degrees bs).map (· + 1)).sum
      have hprod : 2 * (n + 1) * ((degrees bs).sum + 1) ≤ 2 * (n + 1) * (S + 1) := by
        gcongr
      have hm' := hm.trans hprod
      simp only [compiledOps, choicePoly_length, degrees, List.map_cons, List.sum_cons]
      change _ ≤ 8 * (n + 1 + S)^2
      change choiceOps b.factors ≤ 3 * n * (n + 1) at hc
      change compiledOps bs ≤ 8 * S^2 at ih
      nlinarith [Nat.zero_le (n * S), Nat.zero_le (n^2), Nat.zero_le S]

/-- Bound for actual dense-array arithmetic, not an unrelated free budget. -/
theorem compiled_ops_quadratic (bs : List Block)
    (h : ∀ b ∈ bs, 1 ≤ b.factors.length) :
    compiledOps bs ≤ 32 * (degrees bs).sum^2 := by
  have hb := compiled_ops_bound bs
  have hp : ∀ d ∈ degrees bs, 1 ≤ d := by
    intro d hd
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
    exact h b hb
  have hc := occupied_count_bound (degrees bs) hp
  rw [size_identity] at hb
  nlinarith

end CorrelatedConcordance
