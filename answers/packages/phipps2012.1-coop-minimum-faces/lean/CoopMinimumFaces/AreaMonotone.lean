module

public import CoopMinimumFaces.AreaDefs

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces.Area
open Finset
noncomputable section
open scoped Classical

variable {I V T : Type} [Fintype I]
variable {s : Equiv.Perm I} {r : I → V} {p : I → V → ℤ}
variable [Fintype T] {f : T → V × V × V}


def cross (s : Equiv.Perm I) (A B : I → I → ℤ) : ℤ :=
  ∑ i, ∑ j, (A i j * B (s i) (s j) - A i (s j) * B (s i) j)

lemma shift (A B : I → ℤ) (e : Equiv.Perm I) :
    ∑ i, A (e i) * B i = ∑ i, A i * B (e.symm i) := by
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp e (fun i => A i * B (e.symm i))

lemma cross_eq (A B : I → I → ℤ) (e : Equiv.Perm I) :
    cross e A B + cross e B A = ∑ i, ∑ j, A i j * mixed e B i j := by
  have h (i : I) :
      ∑ j, (B i j * A (e i) (e j) - B i (e j) * A (e i) j) =
      ∑ j, A (e i) j * (B i (e.symm j) - B i (e j)) := by
    simp only [mul_comm (B i _), mul_sub, sum_sub_distrib]
    rw [shift (A (e i)) (B i) e]
  have h' : cross e B A = ∑ i, ∑ j, A i j *
      (B (e.symm i) (e.symm j) - B (e.symm i) (e j)) := by
    unfold cross
    simp only [h]
    simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp e (fun i =>
      ∑ j, A i j * (B (e.symm i) (e.symm j) - B (e.symm i) (e j)))
  rw [h', cross, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_sub_distrib, shift (A i) (B (e i)) e, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold mixed
  ring

lemma polarization (A B : I → I → ℤ) (e : Equiv.Perm I) :
    2 * (area e A - area e B) =
    ∑ i, ∑ j, (A i j - B i j) * (mixed e A i j + mixed e B i j) := by
  have t (a b c d : ℤ) : (a - b) * (c + d) = a*c - b*d + a*d - b*c := by ring
  simp only [t, sum_add_distrib, sum_sub_distrib, ← cross_eq]
  change 2 * (cross e A A - cross e B B) = _
  ring

theorem monotone {A B : I → I → ℤ} (ha : regular s A) (hb : regular s B)
    (hl : ∀ i j, B i j ≤ A i j) (hd : ∀ i, B i i = A i i)
    (hr : ∀ i, B i (s i) = A i (s i)) (hl' : ∀ i, B (s i) i = A (s i) i) :
    area s B ≤ area s A := by
  have h : 0 ≤ 2 * (area s A - area s B) := by
    rw [polarization]
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    by_cases h : i = j
    · subst j
      simp [hd]
    by_cases g : s i = j
    · subst j
      simp [hr]
    by_cases k : s j = i
    · subst i
      simp [hl']
    exact mul_nonneg (sub_nonneg.mpr (hl i j)) (add_nonneg (ha i j h g k) (hb i j h g k))
  omega

end
end CoopMinimumFaces.Area
