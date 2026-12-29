module

public import InversionMoments.Transform

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n : ℕ}

theorem alignment_swap (a : Fin n) (X Y : Order n) :
    aligned a X Y ↔ aligned a Y X := by
  simp only [aligned,signAgreement,eq_comm (a := (X _).2)]

theorem alignment_flip (a : Fin n) (X Y : Order n) :
    aligned a X (flipOrder Y) ↔ ¬ aligned a X Y := by
  have z : signAgreement X (flipOrder Y) = -signAgreement X Y := by
    rw [signAgreement,signAgreement,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    cases eq : (X i).2 <;> cases g : (Y i).2 <;> simp [flipOrder,g]
  have u : (X a).2 = (flipOrder Y a).2 ↔ (X a).2 ≠ (Y a).2 := by
    cases eq : (X a).2 <;> cases g : (Y a).2 <;> simp [flipOrder,g]
  rw [aligned,aligned,z,u]
  rcases lt_trichotomy (signAgreement X Y) 0 with b|b|b
  · simp [b,b.ne,b.not_gt]
  · simp [b]
  simp [b,b.ne',b.not_gt]

private theorem turn_right (a : Fin n) (k s : ℕ) (X Y : Order n) :
    magnitude a k X (turn s Y) = magnitude a k X Y := by
  have e : aligned a X (turn s Y) ↔ aligned a X Y := Iff.rfl
  simp only [magnitude,e,norm_turn,norm_flip_turn]

private theorem turn_left (a : Fin n) (k s : ℕ) (X Y : Order n) :
    magnitude a k (turn s X) Y = magnitude a k X Y := by
  have z (Z : Order n) : ‖moment k (turn s X) Z‖ = ‖moment k X Z‖ := by
    rw [swap_moment k Z (turn s X),norm_star,norm_turn,swap_moment k X Z,norm_star]
  have e : aligned a (turn s X) Y ↔ aligned a X Y := Iff.rfl
  simp only [magnitude,e,z]

private theorem flip_right (a : Fin n) (k : ℕ) (X Y : Order n) :
    magnitude a k X (flipOrder Y) = magnitude a k X Y := by
  simp only [magnitude,alignment_flip,flip_twice,ite_not]

private theorem flip_left (a : Fin n) (k : ℕ) (X Y : Order n) :
    magnitude a k (flipOrder X) Y = magnitude a k X Y := by
  have z : ‖moment k (flipOrder X) Y‖ = ‖moment k X (flipOrder Y)‖ := by
    have e := norm_both k X (flipOrder Y)
    rwa [flip_twice] at e
  have e : aligned a (flipOrder X) Y ↔ ¬ aligned a X Y := by
    rw [alignment_swap,alignment_flip,alignment_swap]
  simp only [magnitude,e,norm_both,z,ite_not]

theorem reading_invariant (n : ℕ) (a : Fin n) (k s t : ℕ) (b c : Bool) (X Y : Order n) :
    magnitude a k (reading s b X) (reading t c Y) = magnitude a k X Y := by
  cases b <;> cases c <;> simp [reading,turn_left,turn_right,flip_left,flip_right]

theorem zero_sign (n : ℕ) (X Y : Order n) :
    moment 0 X Y = (signAgreement X Y : ℂ) / n := by
  rw [moment,signAgreement,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  cases e : (X i).2 <;> cases g : (Y i).2 <;> simp [coordinate,factor,angle,phase,e,g]

theorem orientation_good (n : ℕ) (a : Fin n) (X Y : Order n) (v : ℝ)
    (h : ‖moment 0 X Y - (v : ℂ)‖ < v) :
    aligned a X Y ∧ ∀ k s t : ℕ, ∀ b c : Bool,
      magnitude a k (reading s b X) (reading t c Y) = ‖moment k X Y‖ := by
  rw [zero_sign,← Complex.ofReal_natCast,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  have z : 0 < signAgreement X Y / (n : ℝ) := by linarith [abs_lt.mp h]
  have u : aligned a X Y := Or.inl (lt_of_not_ge fun e => z.not_ge
    (div_nonpos_of_nonpos_of_nonneg e (Nat.cast_nonneg _)))
  exact ⟨u,fun k s t b c => by rw [reading_invariant,magnitude,ite_eq_left u]⟩

end InversionMoments
