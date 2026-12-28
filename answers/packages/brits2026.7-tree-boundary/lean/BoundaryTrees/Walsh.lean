module

public import BoundaryTrees.Character

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}

@[simp] lemma kernel_zero (r : X → Character) : kernel r 0 = 1 := by simp [kernel]
@[simp] lemma zero_kernel (r : X → Character) : kernel 0 r = 1 := by simp [kernel]

lemma kernel_flip (r g : X → Character) : kernel r g = kernel g r := by
  unfold kernel
  exact prod_congr rfl fun i _ => chi_flip _ _

variable [DecidableEq X]

lemma card_ne (X : Type) [Fintype X] [DecidableEq X] :
    (Fintype.card (X → Character) : ℝ) ≠ 0 := by
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne'

lemma kernel_orth (r p : X → Character) :
    (∑ g, kernel r g * kernel p g) =
      if r = p then (Fintype.card (X → Character) : ℝ) else 0 := by
  simp only [kernel,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : X => Character) (fun i h => chi (r i) h * chi (p i) h)]
  simp only [chi_orth]
  split
  · next e =>
      rw [e]
      have card : Fintype.card Character = 4 := by simp [Character,ZMod.card]
      simp [card]
  next ne =>
    obtain ⟨i,v⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ i) (ite_eq_right v)

/-- `lem:walsh` Fourier inversion for the log coordinates on all taxon labels. -/
theorem Proof.invert {X : Type} [Fintype X] [DecidableEq X] (U : Signal X) (g : X → Character) :
    (∑ r, kernel r g * walsh U r) = U g := by
  let c := (Fintype.card (X → Character) : ℝ)
  simp only [walsh,mul_left_comm (kernel _ g) (Fintype.card (X → Character) : ℝ)⁻¹]
  rw [← Finset.mul_sum]
  conv => lhs;rhs;simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  have rw' (d e : X → Character) :
      (∑ i, kernel i d * kernel i e) = if d = e then c else 0 := by
    simp_rw [kernel_flip _ d,kernel_flip _ e]
    exact kernel_orth d e
  simp only [← Finset.sum_mul,rw',ite_mul,zero_mul]
  simp [c]

lemma at_zero (U : Signal X) (h : healthy U) : ∑ r, index U r = 0 := by
  simpa [index,h.1] using Proof.invert (fun g => Real.log (U g)) 0

/-- `lem:signal` Normalization determines the omitted constant coefficient. -/
theorem Proof.signal {X : Type} [Fintype X] [DecidableEq X] (U V : Signal X)
    (u : healthy U) (v : healthy V) :
    U = V ↔ ∀ r ≠ 0, index U r = index V r := by
  constructor
  · rintro rfl
    exact fun _ _ => rfl
  intro w
  have z : index U = index V := by
    funext p
    by_cases ne : p = 0
    · subst p
      have e := sum_congr (s₁ := univ.erase (0 : X → Character)) rfl
        (fun r a => w r (mem_erase.mp a).1)
      rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),at_zero _ u,at_zero _ v] at e
      exact neg_injective (by simpa using e)
    exact w _ ne
  funext g
  have r := Proof.invert (fun y => Real.log (U y)) g
  change (∑ p, kernel p g * index U p) = _ at r
  rw [z] at r
  have t := r.symm.trans (Proof.invert (fun y => Real.log (V y)) g)
  rw [← Real.exp_log (u.2 g),← Real.exp_log (v.2 g),t]

lemma walsh_add (U V : Signal X) (r : X → Character) :
    walsh (fun g => U g + V g) r = walsh U r + walsh V r := by
  simp [walsh,mul_add,sum_add_distrib]

lemma walsh_sum {α : Type} (I : Finset α) (U : α → Signal X) (r : X → Character) :
    walsh (fun g => ∑ i ∈ I, U i g) r = ∑ i ∈ I, walsh (U i) r := by
  simp only [walsh,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]

lemma walsh_kernel (p r : X → Character) (a : ℝ) :
    walsh (fun g => kernel p g * a) r = if r = p then a else 0 := by
  have e (g) : kernel r g * (kernel p g * a) = kernel r g * kernel p g * a :=
    (mul_assoc ..).symm
  rw [walsh]
  simp only [e,← Finset.sum_mul,kernel_orth]
  split <;> simp

end
end BoundaryTrees
