module
public import WindowEntropy.Defs

/-! Walsh orthogonality, reconstruction and absolute coefficient mass. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset
variable {b : Nat}

theorem toggle_twice (i : Fin b) (j : Finset (Fin b)) : toggle i (toggle i j) = j := by
  by_cases h : i∈j <;> simp [toggle,h]

theorem walsh_insert (a j : Finset (Fin b)) (i : Fin b) (h : i ∉ j) :
    walsh a (insert i j) = if i∈a then -walsh a j else walsh a j := by
  unfold walsh
  by_cases u : i∈a
  · rw [inter_insert_of_mem u,card_insert_of_notMem (by simp [h]),pow_succ,ite_eq_left u]
    ring
  rw [inter_insert_of_notMem u,ite_eq_right u]

theorem walsh_flip (a j : Finset (Fin b)) (i : Fin b) :
    walsh a (toggle i j) = if i∈a then -walsh a j else walsh a j := by
  by_cases h : i∈j
  · have e := walsh_insert a (j.erase i) i (by simp)
    rw [insert_erase h] at e
    rw [toggle,ite_eq_left h,e]
    split <;> simp
  exact (congrArg (walsh a) (ite_eq_right h : toggle i j = _)).trans (walsh_insert a j i h)

theorem walsh_point (b : Nat) (a x : Finset (Fin b)) :
    coeff (fun j => walsh x j) a = if a=x then 1 else 0 := by
  unfold coeff
  by_cases e : a=x
  · subst x
    have t : ∀ j, walsh a j * walsh a j = 1 := by
      intro j
      rw [←sq,←sq_abs]
      simp [walsh]
    simp [t,Fintype.card_finset]
  rw [ite_eq_right e,div_eq_zero_iff]
  left
  obtain ⟨i,hi⟩ : ∃ i, ¬(i∈a ↔ i∈x) := by
    by_contra! g
    exact e (Finset.ext g)
  apply sum_involution (fun j _ => toggle i j)
  · intro j _
    simp only [walsh_flip]
    split_ifs <;> first | ring1 | tauto
  · intro j _ _ hj
    have : i ∈ toggle i j ↔ i ∉ j := by by_cases u : i∈j <;> simp [toggle,u]
    rw [hj] at this
    tauto
  · exact fun _ _ => mem_univ _
  · exact fun j _ => toggle_twice i j

theorem synthesis (s : Finset (Fin b) → ℝ) (x : Finset (Fin b)) :
    ∑ a, walsh x a * coeff s a = s x := by
  have h (a j : Finset (Fin b)) : walsh x a * (walsh a j * s j) =
      walsh x a * walsh j a * s j := by
    have eq : walsh a j = walsh j a := by simp [walsh,inter_comm]
    rw [eq,mul_assoc]
  simp only [coeff,←mul_div_assoc,mul_sum,h]
  rw [←sum_div,sum_comm,sum_div]
  have v (j : Finset (Fin b)) :
      (∑ a, walsh x a * walsh j a * s j)/(2:ℝ)^b = (if x=j then 1 else 0)*s j := by
    rw [←sum_mul,mul_div_right_comm]
    exact congrArg (· * s j) (walsh_point b x j)
  simp [v]

theorem affine_coefficients (b : Nat) (s : Finset (Fin b) → ℝ)
    (one : s ∅=1) (signs : ∀ j, |s j|=1) :
    (∑ a,coeff s a)=1 ∧ (∑ a,(coeff s a)^2)=1 ∧
    (∑ a,|coeff s a|)^2 ≤ (2:ℝ)^b := by
  have e : (∑ a,(coeff s a)^2)=1 := by
    have aux (a) : (coeff s a)^2 =
        (∑ j, walsh j a * coeff s a * s j)/(2^b) := by
      rw [sq]
      conv_lhs => lhs; unfold coeff
      rw [div_mul_eq_mul_div,sum_mul]
      congr 1
      exact sum_congr rfl fun j _ => by
        rw [show walsh a j = walsh j a by simp [walsh,inter_comm]]
        ring
    simp_rw [aux]
    rw [←sum_div,sum_comm]
    have t : ∀ j, s j*s j = 1 := fun j => by rw [←sq,←sq_abs,signs]; norm_num
    simp only [←sum_mul,synthesis,t]
    simp [Fintype.card_finset]
  refine ⟨by simpa [walsh,one] using synthesis s ∅,e,?_⟩
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Finset (Fin b)))
    (fun i => |coeff s i|) (fun _ => (1:ℝ))
  simpa [sq_abs,e,Fintype.card_finset] using hs
end WindowEntropy
