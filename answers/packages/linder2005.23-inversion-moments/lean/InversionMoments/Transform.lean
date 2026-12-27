module

public import InversionMoments.GaugeDefs
public import InversionMoments.Eigen

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n : ℕ}

private theorem phase_flip (k : ℕ) (j : Fin n) :
    phase (angle n k) ((n-j.val)%n) = star (phase (angle n k) j) := by
  have hn := Nat.zero_le _ |>.trans_lt j.isLt
  have p := wave_period k 1 hn
  simp only [Nat.cast_one,mul_one] at p
  change wave _ = star (wave _)
  rw [wave_mod k _ hn,Nat.cast_sub j.isLt.le,mul_sub,sub_eq_add_neg,wave_add,p,one_mul]
  simp [wave,← Complex.exp_conj]

theorem coordinate_flip (k : ℕ) (X : Order n) (g : Fin n) :
    coordinate k (flipOrder X) g = -star (coordinate k X g) := by
  simp only [coordinate,flipOrder,factor,phase_flip]
  cases q : (X g).2 <;> simp

theorem coordinate_turn (k s : ℕ) (X : Order n) (g : Fin n) :
    coordinate k (turn s X) g = phase (angle n k) s * coordinate k X g := by
  have hn := Nat.zero_le _ |>.trans_lt (X g).1.isLt
  have q : phase (angle n k) (((X g).1.val + s)%n) =
      phase (angle n k) s * phase (angle n k) (X g).1 := by
    change wave _ = wave _ * wave _
    rw [wave_mod k _ hn,Nat.cast_add,mul_add,wave_add,mul_comm]
  simp only [coordinate,turn,factor,q]
  split <;> simp

private theorem norm_second (k : ℕ) (X Y Z : Order n) (z : ℂ)
    (p : ‖z‖ = 1) (h : ∀ g, coordinate k Z g = z * coordinate k Y g) :
    ‖moment k X Z‖ = ‖moment k X Y‖ := by
  have t : moment k X Z = z * moment k X Y := by
    rw [moment,moment,← mul_div_assoc,mul_sum]
    exact congrArg (· / (n : ℂ)) (sum_congr rfl fun i _ => by rw [h,mul_left_comm])
  rw [t,norm_mul,p,one_mul]

theorem norm_turn (k s : ℕ) (X Y : Order n) :
    ‖moment k X (turn s Y)‖ = ‖moment k X Y‖ :=
  norm_second k X Y _ _ (Complex.norm_exp_ofReal_mul_I _) (coordinate_turn k s Y)

theorem norm_flip_turn (k s : ℕ) (X Y : Order n) :
    ‖moment k X (flipOrder (turn s Y))‖ = ‖moment k X (flipOrder Y)‖ := by
  refine norm_second k X _ _ (star (phase (angle n k) s)) ?_ ?_
  · rw [norm_star]
    exact Complex.norm_exp_ofReal_mul_I _
  intro i
  rw [coordinate_flip,coordinate_turn,coordinate_flip,star_mul,mul_neg,mul_comm]

theorem norm_both (k : ℕ) (X Y : Order n) :
    ‖moment k (flipOrder X) (flipOrder Y)‖ = ‖moment k X Y‖ := by
  have q : moment k (flipOrder X) (flipOrder Y) = moment k Y X := by
    simp only [moment,coordinate_flip,star_neg,star_star,neg_mul_neg]
    simp [mul_comm]
  rw [q,swap_moment,norm_star]

theorem flip_twice (X : Order n) : flipOrder (flipOrder X) = X := by
  funext i
  apply Prod.ext
  · apply Fin.ext
    let j := (X i).1
    change (n - ((n-j.val)%n))%n = j.val
    by_cases e : j.val=0
    · simp [e]
    rw [Nat.mod_eq_of_lt (by omega : n-j.val<n),Nat.sub_sub_self j.isLt.le,
      Nat.mod_eq_of_lt j.isLt]
  simp [flipOrder]

end InversionMoments
