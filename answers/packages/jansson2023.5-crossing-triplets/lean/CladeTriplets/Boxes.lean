module
public import CladeTriplets.Patterns
@[expose] public noncomputable section
namespace CladeTriplets
open scoped Classical
open Finset
variable {n : ℕ} {T S : Tree n} {U V A B H : Clade n} {a b c : Fin n}

variable {C : Clade n}

def atom (w : Fin n → ℚ) (A : Clade n) (x : Fin n) := if x ∈ A then w x else 0

theorem atoms (w : Fin n → ℚ) (A : Clade n) : ∑ x, atom w A x = quantity w A := by
  simp only [atom,sum_ite_mem,univ_inter,quantity]

theorem product_volume (u v w : Fin n → ℚ) :
    volume (fun x y z => u x * v y * w z) = (∑ x, u x) * (∑ y, v y) * ∑ z, w z := by
  simp only [volume,← mul_sum,← sum_mul]

def inside (A B C : Clade n) : Rule n := fun x y z => x ∈ A ∧ y ∈ B ∧ z ∈ C

theorem disjoint_box (w : Fin n → ℚ) (i : Disjoint A B) (j : Disjoint A C)
    (l : Disjoint B C) :
    volume (score w (inside A B C)) = quantity w A * quantity w B * quantity w C := by
  rw [← atoms,← atoms,← atoms,← product_volume]
  congr 1
  funext x y z
  have a := disjoint_left.mp i
  have b := disjoint_left.mp j
  have c := disjoint_left.mp l
  simp only [atom,score,inside,Distinct]
  grind

theorem pair_box (w : Fin n → ℚ) (i : Disjoint A C) :
    volume (score w (inside A A C)) = 2 * pairWeight w A * quantity w C := by
  have eq : score w (inside A A C) = fun x y z =>
      atom w A x * atom w A y * atom w C z -
      (if x = y then atom (fun x => w x ^ 2) A x * atom w C z else 0) := by
    funext x y z
    have e := disjoint_left.mp i
    by_cases m : x = y
    · subst y
      simp [score,Distinct,atom]
      split_ifs <;> ring
    simp only [score,Distinct,atom,inside,ite_eq_right m]
    grind
  rw [eq]
  simp only [volume,sum_sub_distrib,sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,
    ite_true,← mul_sum,← sum_mul,atoms,pairWeight]
  ring

theorem volume_sum {ι : Type*} (I : Finset ι) (g : ι → Score n) :
    volume (fun a b c => ∑ i ∈ I, g i a b c) = ∑ i ∈ I, volume (g i) := by
  unfold volume
  conv_lhs => enter [2,a,2,b];rw [sum_comm]
  conv_lhs => enter [2,a];rw [sum_comm]
  rw [sum_comm]

theorem volume_score_sum {ι : Type*} (I : Finset ι) (P : Rule n) (q : ι → Rule n)
    (w : Fin n → ℚ)
    (h : ∀ a b c, Distinct a b c → (P a b c ↔ ∃ i ∈ I, q i a b c))
    (uniq : ∀ a b c, Distinct a b c → ∀ i ∈ I, q i a b c → ∀ j ∈ I, q j a b c → i = j) :
    volume (score w P) = ∑ i ∈ I, volume (score w (q i)) := by
  rw [← volume_sum I (fun i => score w (q i))]
  congr 1
  funext a b c
  by_cases m : Distinct a b c
  · by_cases d : P a b c
    · obtain ⟨i,g,l⟩ := (h a b c m).mp d
      rw [sum_eq_single_of_mem i g]
      · simp [score,m,d,l]
      intro j v n
      have k : ¬q j a b c := fun t => n (uniq _ _ _ m _ v t _ g l)
      simp [score,k]
    rw [score,ite_eq_right (by tauto),eq_comm]
    apply sum_eq_zero
    intro i v
    exact ite_eq_right (fun t => d ((h a b c m).mpr ⟨i,v,t.2⟩))
  simp [score,m]

end CladeTriplets
