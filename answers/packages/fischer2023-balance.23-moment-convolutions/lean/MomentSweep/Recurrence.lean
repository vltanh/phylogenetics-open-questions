module

public import MomentSweep.Plane
public import MomentSweep.Resolvent
import all MomentSweep.Defs

public section
namespace MomentSweep

private def factor (r u v d : ℕ) : ℕ :=
  if u+v ≤ r then r.choose u * (r-u).choose v * d^(r-u-v) else 0

private theorem binomial_extra_zeros (a b n L : ℕ) (h : n ≤ L) :
    (a+b)^n = ∑ i ∈ Finset.range (L+1),
      if i ≤ n then n.choose i * a^i * b^(n-i) else 0 := by
  rw [add_pow]
  simp only [Nat.cast_id]
  calc
    _ = ∑ i ∈ Finset.range (n+1), if i ≤ n then n.choose i * a^i * b^(n-i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [if_pos (by omega : i ≤ n)]
      ring
    _ = _ := by
      apply Finset.sum_subset
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i _ hi
        simp only [Finset.mem_range] at hi
        simp [show ¬ i ≤ n by omega]

private theorem trinomial_split (a b d r : ℕ) (hr : 0 < r) :
    (a+b+d)^r = a^r+b^r +
      ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r, factor r u v d * a^u * b^v := by
  have expand :
      (∑ u ∈ Finset.range r, a^u * (b+d)^(r-u) * r.choose u) =
      ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range (r+1), factor r u v d * a^u * b^v := by
    apply Finset.sum_congr rfl
    intro u hu
    have hu' := Finset.mem_range.mp hu
    rw [binomial_extra_zeros b d (r-u) r (by omega), Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    have test : u+v ≤ r ↔ v ≤ r-u := by omega
    simp only [factor, test]
    split_ifs <;> ring
  have last : (∑ u ∈ Finset.range r, factor r u r d * a^u * b^r) = b^r := by
    rw [Finset.sum_eq_single 0]
    · simp [factor]
    · intro u _ hn
      have h' : ¬ u+r ≤ r := by omega
      simp [factor,h']
    · intro h
      have hl : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
      exact (h hl).elim
  rw [add_assoc, add_pow, Finset.sum_range_succ]
  simp only [Nat.cast_id]
  rw [expand]
  simp_rw [Finset.sum_range_succ]
  rw [Finset.sum_add_distrib, last]
  simp <;> ring

private theorem plane_card (n : ℕ) : Fintype.card (Plane n) = cat n := by
  rw [← planeTotal_zero, planeTotal_sum, Fintype.card_eq_sum_ones]
  simp only [pow_zero]

private theorem root_monomial (i j u v c : ℕ) :
    (∑ l : Plane i, ∑ t : Plane j, c*l.val.score^u*t.val.score^v) =
      c * total PlaneAt u i * total PlaneAt v j := by
  simp only [planeTotal_sum, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem root_sum (r i j : ℕ) (hr : 0 < r) :
    (∑ l : Plane i, ∑ t : Plane j, (l.val.score + t.val.score + Nat.dist i j)^r) =
    total PlaneAt r i * cat j + cat i * total PlaneAt r j +
      ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r,
        factor r u v (Nat.dist i j) * total PlaneAt u i * total PlaneAt v j := by
  simp_rw [trinomial_split _ _ _ _ hr, Finset.sum_add_distrib]
  have left : (∑ l : Plane i, ∑ _t : Plane j, l.val.score^r) = total PlaneAt r i * cat j := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      plane_card, planeTotal_sum]
    exact Nat.mul_comm _ _
  have right : (∑ _l : Plane i, ∑ t : Plane j, t.val.score^r) = cat i * total PlaneAt r j := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, plane_card, planeTotal_sum, Nat.cast_id]
  rw [left, right]
  congr 1
  calc
    _ = ∑ l : Plane i, ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r, ∑ t : Plane j,
          factor r u v (Nat.dist i j) * l.val.score^u * t.val.score^v := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Plane j))) (t := Finset.range r)]
    _ = ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r, ∑ l : Plane i, ∑ t : Plane j,
          factor r u v (Nat.dist i j) * l.val.score^u * t.val.score^v := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Plane i))) (t := Finset.range r)]
    _ = _ := by simp only [root_monomial]

private noncomputable def piece (r n i : ℕ) : ℕ :=
  total PlaneAt r i * cat (n-i) + cat i * total PlaneAt r (n-i) +
    ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r,
      factor r u v (Nat.dist i (n-i)) * total PlaneAt u i * total PlaneAt v (n-i)

private theorem tail_sum_symm (r n : ℕ) :
    (∑ i ∈ Finset.range (n+1), total PlaneAt r i * cat (n-i)) =
      ∑ i ∈ Finset.range (n+1), cat i * total PlaneAt r (n-i) := by
  rw [← Finset.sum_range_reflect (fun i => total PlaneAt r i * cat (n-i)) (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h₁ : n+1-1-i = n-i := by omega
  have h₂ : n-(n-i) = i := by omega
  rw [h₁, h₂, Nat.mul_comm]

private theorem interior_sum (r n : ℕ) :
    (∑ i ∈ Finset.range (n+1), ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r,
      factor r u v (Nat.dist i (n-i)) * total PlaneAt u i * total PlaneAt v (n-i)) =
    source r n := by
  unfold source
  simp_rw [Finset.sum_comm (s := Finset.range (n+1)) (t := Finset.range r)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : u+v ≤ r
  · simp only [factor, if_pos h, weighted, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp [factor, h]

theorem plane_recurrence (r n : ℕ) (hr : 0 < r) :
    total PlaneAt r (n+1) =
      source r n + 2 * ∑ i ∈ Finset.range (n+1), cat i * total PlaneAt r (n-i) := by
  rw [planeTotal_succ]
  simp_rw [root_sum r _ _ hr]
  change (∑ i : Fin (n+1), piece r n i.val) = _
  rw [Fin.sum_univ_eq_sum_range (piece r n)]
  simp only [piece, Finset.sum_add_distrib, tail_sum_symm, interior_sum]
  ring

theorem plane_moment (r N : ℕ) (hr : 0 < r) :
    total PlaneAt r N = resolve (source r) N :=
  resolve_unique _ _ (planeTotal_at_leaf r hr) (fun n => plane_recurrence r n hr) N

end MomentSweep
