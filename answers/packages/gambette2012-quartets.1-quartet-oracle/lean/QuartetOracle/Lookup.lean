module

public import QuartetOracle.ProjectionDefs

@[expose] public section

namespace QuartetOracle

theorem deepest_top {I Z : Type} (H : Occurrences I Z)
    (labels : Finset I) (best : I) (hb : best ∈ labels)
    (deep : ∀ i ∈ labels, H.level (H.top i) ≤ H.level (H.top best)) :
    (∃ z, ∀ i ∈ labels, H.atNode i z) ↔
      ∀ i ∈ labels, H.atNode i (H.top best) := by
  constructor
  · rintro ⟨z, hz⟩ i hi
    have a := H.starts best z (hz best hb)
    exact H.interval i z (H.top best) (hz i hi)
      (H.above_of_level _ _ _ (H.starts i z (hz i hi)) a (deep i hi)) a
  exact fun h => ⟨_, h⟩

theorem distance_sums (a b c d r : ℕ) :
    let u := (a + b) + (c + d)
    let v := (a + r + c) + (b + r + d)
    let w := (a + r + d) + (b + r + c)
    v = w ∧ v = u + 2 * r ∧ ((u < v) ↔ 0 < r) ∧ ((u = v) ↔ r = 0) := by
  dsimp
  omega

theorem incidence_total {E C : Type} [Fintype E] [Fintype C] [DecidableEq E]
    (cut : C → Finset E) (h : ∀ c, (cut c).card = 3) :
    (∑ e : E, (1 + ∑ c : C, if e ∈ cut c then 1 else 0)) =
      Fintype.card E + 3 * Fintype.card C := by
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp [h, Nat.mul_comm]

theorem enumeration_cost (N n build query : ℕ) (hn : 6 ≤ n) :
    build * N + query * n.choose 4 ≤ (build + query) * (N + n ^ 4) ∧
      n ^ 4 ≤ 384 * n.choose 4 := by
  constructor
  · rw [Nat.add_mul]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul (by omega) (by omega)
    · exact Nat.mul_le_mul (by omega) ((Nat.choose_le_pow n 4).trans (by omega))
  · have h := Nat.pow_sub_le_descFactorial n 4
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    have aux := Nat.pow_le_pow_left (show n ≤ 2 * (n + 1 - 4) by omega) 4
    rw [mul_pow] at aux
    norm_num [Nat.factorial] at h aux
    omega

end QuartetOracle
