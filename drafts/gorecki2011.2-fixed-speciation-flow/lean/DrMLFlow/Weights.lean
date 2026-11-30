import DrMLFlow.Main

set_option autoImplicit false

namespace DrMLFlow

theorem poisson_ratios_antitone (theta : ℚ) (htheta : 0 ≤ theta) :
    Antitone (poissonRatio theta) := by
  intro i j hij
  unfold poissonRatio
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  apply mul_le_mul_of_nonneg_left _ htheta
  exact_mod_cast Nat.add_le_add_right hij 1

theorem poisson_ratio_product (theta : ℚ) (d : ℕ) :
    ratioProduct (poissonRatio theta) d = theta ^ d / (d.factorial : ℚ) := by
  induction d with
  | zero => simp [ratioProduct]
  | succ d ih =>
    have hfact : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    have hsucc : (d : ℚ) + 1 ≠ 0 := by positivity
    calc
      ratioProduct (poissonRatio theta) (d + 1) =
          ratioProduct (poissonRatio theta) d * poissonRatio theta d := by
        simp [ratioProduct, Finset.prod_range_succ]
      _ = theta ^ (d + 1) / ((d + 1).factorial : ℚ) := by
        rw [ih]
        simp only [poissonRatio, Nat.factorial_succ, pow_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp
        <;> ring

theorem increasing_slot_index {d : ℕ} (slot : Fin d → ℕ) (hs : StrictMono slot) :
    ∀ i, i.val ≤ slot i := by
  have aux : ∀ k, ∀ hk : k < d, k ≤ slot ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < d := by omega
      have hprev := ih hk'
      have hstep : slot ⟨k, hk'⟩ < slot ⟨k + 1, hk⟩ :=
        hs (show (⟨k, hk'⟩ : Fin d) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      omega
  intro i
  exact aux i.val i.isLt

/-- Any d distinct slots, written in increasing order, have no greater product
than the first d nonnegative nonincreasing marginal slots. -/
theorem prefix_slots_dominate (q : ℕ → ℚ) (hq : Antitone q) (hpos : ∀ i, 0 ≤ q i)
    {d : ℕ} (slot : Fin d → ℕ) (hs : StrictMono slot) :
    (∏ i : Fin d, q (slot i)) ≤ ratioProduct q d := by
  rw [ratioProduct, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_le_prod₀
  · intro i hi; exact hpos _
  · intro i hi; exact hq (increasing_slot_index slot hs i)

theorem residual_walk_domination {V : Type*} (C : ResidualCertificate V)
    (path : ℕ → V) (length : ℕ) (hwalk : IsResidualWalk C path length) :
    C.price (path 0) * WalkGain C path length ≤ C.price (path length) := by
  revert hwalk
  induction length with
  | zero => intro hwalk; simp [WalkGain]
  | succ length ih =>
    intro hwalk
    have hshort : IsResidualWalk C path length := by
      intro i hi; exact hwalk i (by omega)
    have hlast := hwalk length (by omega)
    have hprev := ih hshort
    calc
      C.price (path 0) * WalkGain C path (length + 1) =
          (C.price (path 0) * WalkGain C path length) *
            C.gain (path length) (path (length + 1)) := by
        simp [WalkGain, Finset.prod_range_succ, mul_assoc]
      _ ≤ C.price (path length) * C.gain (path length) (path (length + 1)) :=
        mul_le_mul_of_nonneg_right hprev hlast.2
      _ ≤ C.price (path (length + 1)) := C.domination _ _ hlast.1

theorem residual_cycle_bound {V : Type*} (C : ResidualCertificate V)
    (path : ℕ → V) (length : ℕ) (hwalk : IsResidualWalk C path length)
    (hclosed : path length = path 0) : WalkGain C path length ≤ 1 := by
  have h := residual_walk_domination C path length hwalk
  rw [hclosed] at h
  exact (mul_le_mul_iff_of_pos_left (C.price_pos (path 0))).mp (by simpa using h)

end DrMLFlow
