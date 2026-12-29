module
public import OrderlySplits.Rotate
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset
variable {h : ℕ} {s t x y : Cube h}

def parity (s x : Cube h) : ZMod 2 := ∑ i, s i * x i

def fiber (s : Cube h) := univ.filter fun x => parity s x = 1

def chi (s x : Cube h) : ℝ := if parity s x = 1 then -1 else 1

theorem parity_symm (s x : Cube h) : parity s x = parity x s := by
  simp [parity,mul_comm]

theorem parity_add (s x y : Cube h) : parity s (x+y) = parity s x + parity s y := by
  simp [parity,mul_add,sum_add_distrib]

theorem parity_basis (s : Cube h) (i : Fin h) : parity s (Pi.single i 1) = s i := by
  simp [parity,Pi.single_apply]

theorem double_zero (s : Cube h) : s + s = 0 := by
  funext i
  change s i + s i = 0
  generalize s i = t
  fin_cases t <;> decide

theorem cancel_iff (s t : Cube h) : s + t = 0 ↔ s = t :=
  ⟨fun e => add_right_cancel (e.trans (double_zero t).symm),fun e => e ▸ double_zero s⟩

theorem bit (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a <;> first | left;rfl | right;rfl

theorem fiber_inj (h : ℕ) : Function.Injective (fiber (h := h)) := by
  intro s t e
  funext i
  have m : Pi.single i 1 ∈ fiber s ↔ Pi.single i 1 ∈ fiber t := by rw [e]
  simp [fiber,parity_basis] at m
  generalize s i = a, t i = b at m ⊢
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp_all

theorem chi_symm (s x : Cube h) : chi s x = chi x s := by rw [chi,parity_symm];rfl

theorem chi_add (s x y : Cube h) : chi s (x+y) = chi s x * chi s y := by
  simp only [chi,parity_add]
  generalize parity s x = a, parity s y = b
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

theorem chi_left (s t x : Cube h) : chi (s+t) x = chi s x * chi t x := by
  rw [chi_symm,chi_add,chi_symm x s,chi_symm x t]

@[simp] theorem chi_zero (s : Cube h) : chi s 0 = 1 := by simp [chi,parity]

@[simp] theorem chi_start (x : Cube h) : chi 0 x = 1 := by rw [chi_symm,chi_zero]

theorem cut_fiber (s x y : Cube h) : cut (fiber s) x y = (1 - chi s (x+y))/2 := by
  rw [chi_add]
  simp only [cut,fiber,mem_filter,mem_univ,true_and,chi]
  split_ifs <;> first | norm_num1;done | tauto

theorem nonzero_bit (n : s ≠ 0) : ∃ i, s i = 1 := by
  by_contra! j
  apply n
  funext i
  have := j i
  change s i = 0
  generalize s i = t at this ⊢
  fin_cases t <;> first | rfl | exact (this rfl).elim

theorem orthogonal (s : Cube h) :
    ∑ x, chi s x = if s = 0 then (Fintype.card (Cube h) : ℝ) else 0 := by
  by_cases n : s = 0
  · simp [n]
  obtain ⟨i,k⟩ := nonzero_bit n
  let a : Cube h := Pi.single i 1
  have e : chi s a = -1 := by simp [chi,a,parity_basis,k]
  have t := Equiv.sum_comp (Equiv.addLeft a) (chi s)
  simp only [Equiv.coe_addLeft,chi_add,e,neg_one_mul,sum_neg_distrib] at t
  rw [ite_eq_right n];linarith

theorem chi_inner (s t : Cube h) :
    ∑ x, chi s x * chi t x = if s = t then (Fintype.card (Cube h) : ℝ) else 0 := by
  simp only [← chi_left,orthogonal,cancel_iff]

theorem mem_character (n : s ≠ 0) : fiber s ∈ characterCuts h :=
  mem_image.mpr ⟨s,mem_erase.mpr ⟨n,mem_univ _⟩,rfl⟩

theorem character_elim {A : Finset (Cube h)} (e : A ∈ characterCuts h) :
    ∃ s : Cube h, s ≠ 0 ∧ fiber s = A := by
  obtain ⟨s,j,l⟩ := mem_image.mp e
  exact ⟨s,(mem_erase.mp j).1,l⟩

end OrderlySplits
