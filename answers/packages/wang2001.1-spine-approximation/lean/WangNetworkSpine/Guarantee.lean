module

public import WangNetworkSpine.Certificate
public import WangNetworkSpine.Paid
public import WangNetworkSpine.Round
public import WangNetworkSpine.Compress
public import WangNetworkSpine.Partition

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

variable {parts : Finset (Sites m)}

lemma charge_le (e : 2*k + 3*r^2 ≤ (18*h+3)*r) : chargeBound r k ≤ h := by
  rcases Nat.eq_zero_or_pos r with rfl|u
  · simp [chargeBound]
  unfold chargeBound
  apply (Nat.div_le_iff_le_mul (by omega : 0 < 18*r)).mpr
  rw [show h*(18*r) = 18*h*r by ring]
  rw [add_mul] at e
  omega

lemma charge_high (e : 2*k + 3*r^2 ≤ (18*h+3)*r) :
    2*k + 3*r^2 ≤ (18*chargeBound r k+3)*r := by
  rcases Nat.eq_zero_or_pos r with rfl|u
  · simpa using e
  have z := (Nat.div_le_iff_le_mul (by omega : 0 < 18*r)).mp
    (show (2*k+3*r^2+15*r-1)/(18*r) ≤ chargeBound r k from le_rfl)
  rw [show chargeBound r k*(18*r) = 18*chargeBound r k*r by ring] at z
  rw [add_mul]
  omega

lemma square_cost {c a b : ℕ} (e : c ≤ a) (d : 2*c + 3*r^2 ≤ (18*b+3)*r)
    (u : r ≤ b) :
    2*c^2 ≤ a*b*(15*b+3) ∧ c^2 ≤ 9*a*b^2 := by
  have h : 2*c ≤ b*(15*b+3) := by
    have z := Nat.mul_le_mul_right b u
    have j : r*(2*b) ≤ r^2 + b^2 := by nlinarith
    nlinarith
  have s : 2*c^2 ≤ a*b*(15*b+3) := by
    rw [mul_assoc a]
    exact le_trans (le_of_eq (by ring : 2*c^2 = c*(2*c))) (Nat.mul_le_mul e h)
  refine ⟨s,?_⟩
  have h' : c ≤ 9*b^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) b]
  exact (le_trans (le_of_eq (by ring : c^2 = c*c)) (Nat.mul_le_mul e h')).trans_eq (by ring)

/-- `thm:general` Comparing the schedule and global chain gives a sublinear ratio on every rooted matrix. -/
theorem Proof.general_ratio {n m : ℕ} (M : Matrix n m) (r k : ℕ)
    (t : Schedule (projections M univ) r k) :
    r ≤ optimum M ∧ ∃ c, Achievable M c ∧ c ≤ k ∧
      2*c^2 ≤ spineCost (projections M univ) * optimum M * (15 * optimum M + 3) ∧
      c^2 ≤ 9 * spineCost (projections M univ) * (optimum M)^2 := by
  obtain ⟨N,u,d⟩ := attained M
  have p := Proof.schedule_lower M r k t N u
  rw [d] at p
  obtain ⟨c,q,v⟩ := Proof.schedule_upper M r k t
  exact ⟨p.1,_,(Proof.one_spine_realizes M).min q,(min_le_right _ _).trans v,
    square_cost (min_le_left _ _) (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      ((min_le_right _ _).trans v)) _) p.2) p.1⟩

/-- `thm:combined` The enhanced denominator bounds the optimum and supports the simultaneous guarantees. -/
theorem Proof.combined_ratio {n m : ℕ} (M : Matrix n m) (hnorm : Nonredundant M)
    (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (T : Finset (Sites m)) (hs : separated M T) (hw : ∀ C ∈ T, visible M univ C)
    (r k : ℕ) (t : Schedule (projections M univ) r k) :
    let B := certBound M parts T r k
    B ≤ optimum M ∧ ∃ c, Achievable M c ∧ c ≤ approxCost M parts ∧ c ≤ k ∧
      2*k + 3*r^2 ≤ (18*B+3)*r ∧ 2*c^2 ≤ approxCost M parts * B * (15*B + 3) ∧
      c^2 ≤ 9 * approxCost M parts * B^2 ∧
      c ≤ span parts + B ∧
      (∀ d : ℕ, (∀ C ∈ nontrivial parts, C.card ≤ d) →
        c ≤ min (2^d-2) (d+1) * B) := by
  let B := certBound M parts T r k
  obtain ⟨N,u,j⟩ := attained M
  have m := Proof.separated_lower M T hs hw N u
  have f := Proof.aggregate_lower M hnorm parts hp N u
  have g := Proof.schedule_lower M r k t N u
  rw [j] at m f g
  obtain ⟨a,b,_,p⟩ := Proof.certified_approximation M hnorm parts hp
  have y := Proof.span_bound M hnorm parts hp
  have q := charge_le g.2
  have z := charge_high g.2
  have bound : B ≤ optimum M := by unfold B certBound; split <;> omega
  have b1 : lowerBound M parts ≤ B := le_max_left _ _
  have a1 : aggregate M parts ≤ B := by unfold B certBound; split <;> omega
  have r1 : r ≤ B := by unfold B certBound; omega
  have k1 : chargeBound r k ≤ B := by unfold B certBound; omega
  have c1 : (nontrivial parts).card ≤ B := (le_max_left _ _).trans b1
  obtain ⟨c,s,v⟩ := Proof.schedule_upper M r k t
  let w := min (approxCost M parts) c
  have k' : w ≤ k := (min_le_right _ _).trans v
  have r' : 2*k + 3*r^2 ≤ (18*B+3)*r := z.trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ k1) _))
  have sq := square_cost (show w ≤ approxCost M parts from min_le_left _ _)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 k') _).trans r') r1
  have d : w ≤ span parts + B := (min_le_left _ _).trans
    ((min_le_right _ _).trans (y.1.trans (Nat.add_le_add_left a1 _)))
  refine ⟨bound,w,a.min s,min_le_left _ _,k',r',sq.1,sq.2,d,?_⟩
  intro l h
  rcases le_total (2^l-2) (l+1) with e|e
  · rw [min_eq_left e]
    exact (min_le_left _ _).trans ((p l h).trans (Nat.mul_le_mul_left _ b1))
  rw [min_eq_right e]
  rw [add_mul,one_mul]
  exact d.trans (Nat.add_le_add_right ((y.2 l h).trans (Nat.mul_le_mul_left _ c1)) _)

end
end WangNetworkSpineChallenge
