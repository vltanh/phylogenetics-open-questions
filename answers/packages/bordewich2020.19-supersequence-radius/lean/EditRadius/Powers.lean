module

public import EditRadius.Floor
public import EditRadius.Extreme
public import EditRadius.Copies

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem side_bill_lt {E p : ℕ} (hp : 0 < p) {w : Count E → ℕ}
    (hw : mass w ≤ p*(E+1)) (c : Count E) :
    bill w (sep p c) < p*(E+1)^2*p := by
  calc
    bill w (sep p c) ≤ mass w * (p*E) := by
      unfold mass bill
      rw [sum_mul]
      refine sum_le_sum fun e _ => Nat.mul_le_mul_left _ ?_
      have hc := Nat.mul_le_mul_left p (Nat.le_of_lt_succ c.isLt)
      have he := Nat.mul_le_mul_left p (Nat.le_of_lt_succ e.isLt)
      unfold sep Nat.dist
      omega
    _ ≤ p*(E+1) * (p*E) := Nat.mul_le_mul_right _ hw
    _ < p*(E+1) * (p*(E+1)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self E) hp)
        (by positivity)
    _ = _ := by ring

/-- **Lemma 28** (`lem:round`). Combined integer weights give the scalar inequality and its equality certificate with bounded mass. -/
theorem combine_weights (E p l : ℕ) (hp : 0 < p) (hl : l ≤ p*E)
    (g : Count E → ℕ) (hg : g 0 = l)
    (len : ∀ c, Nat.dist (p*c.val) l ≤ g c) :
    ∃ w, rounds (sep p) g w ∧ mass w ≤ 2*p^2*(E+1)^2 := by
  obtain ⟨a, ma, ha⟩ := adjacent_weights E p l hp hl
  obtain ⟨b, pos, mb, hb⟩ := extreme_weights E p l hp g hg
  let K := p*(E+1)^2
  let w := fun e => K * a e + b e
  have mw : mass w = K*p + mass b := by
    unfold mass at ma ⊢
    simp only [w, sum_add_distrib, ← mul_sum, ma]
  refine ⟨w, ⟨mw.symm ▸ Nat.add_pos_right _ pos, fun c => ?_⟩, ?_⟩
  · have cost : bill w (sep p c) = K * bill a (sep p c) + bill b (sep p c) := by
      simp only [bill, w, add_mul, mul_assoc, sum_add_distrib, mul_sum]
    rw [cost, ha c, ← mul_assoc, mw, add_mul]
    rcases (len c).eq_or_lt with tight | strict
    · obtain ⟨bound, endpoint⟩ := hb c tight.symm
      rw [tight]
      refine ⟨Nat.add_le_add_left bound _, fun eq => ?_⟩
      obtain ⟨e, he, identity⟩ := endpoint (Nat.add_left_cancel eq)
      exact ⟨e, Nat.add_pos_right _ he, identity⟩
    · have slack : K*p * Nat.dist (p*c.val) l + bill b (sep p c) < K*p * g c := by
        calc
          _ < K*p * Nat.dist (p*c.val) l + K*p := Nat.add_lt_add_left (side_bill_lt hp mb c) _
          _ ≤ K*p * g c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ strict
      have lt := Nat.lt_add_right (mass b * g c) slack
      exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  · rw [mw]
    calc
      K*p + mass b ≤ K*p + p*(E+1) := Nat.add_le_add_left mb _
      _ ≤ K*p + p*(E+1)*((E+1)*p) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ = _ := by unfold K; ring

/-- **Lemma 29** (`lem:joint`). Scalar rounding for distances from the output of a slot to powers of a nonempty period. -/
theorem power_weights (A U : Word) (E : ℕ) (hu : 0 < U.length)
    (len : A.length ≤ U.length*E) :
    ∃ w : Count E → ℕ,
      rounds (sep U.length) (fun c => lev A (copies U c.val)) w ∧
      mass w ≤ 2*U.length^2*(E+1)^2 := by
  refine combine_weights E U.length A.length hu len _ ?_ ?_
  · change lev A [] = A.length
    exact le_antisymm (by simpa using lev_max A []) (by simpa using (lev_band A []).1)
  · intro c
    have h := lev_band A (copies U c.val)
    have hlen : (copies U c.val).length = U.length * c.val := by simp [copies, Nat.mul_comm]
    rw [hlen] at h
    unfold Nat.dist
    omega

end EditRadius
