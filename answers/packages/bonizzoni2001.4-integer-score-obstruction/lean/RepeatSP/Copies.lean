module
public import RepeatSP.Plan
@[expose] public noncomputable section
namespace RepeatSP
open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {w : I → Word} {n : ℕ}

def rotate (i j : I) (z : (I → J) × J × J) : (I → J) × J × J :=
  (fun k => if k = i then z.2.1 else if k = j then z.2.2 else z.1 k, z.1 i, z.1 j)

def rotation (i j : I) (ne : i ≠ j) : ((I → J) × J × J) ≃ ((I → J) × J × J) := by
  have inv : Function.Involutive (rotate (J := J) i j) := by
    rintro ⟨s,a,b⟩
    simp only [rotate,↓reduceIte,Ne.symm ne,Prod.mk.injEq,and_true]
    funext k
    split_ifs with u v
    · rw [u]
    · rw [v]
    rfl
  exact ⟨rotate i j,rotate i j,inv,inv⟩

theorem averagePair {I J : Type} [Fintype I] [Fintype J] (i j : I) (ne : i ≠ j)
    (cost : J → J → ℕ) :
    Fintype.card J * (Fintype.card J * ∑ s : I → J, cost (s i) (s j)) =
      Fintype.card (I → J) * ∑ a, ∑ b, cost a b := by
  have h := Equiv.sum_comp (rotation (J := J) i j ne)
    (fun z => cost (z.2.1) (z.2.2))
  change (∑ z : (I → J) × J × J, cost (z.1 i) (z.1 j)) =
    ∑ z : (I → J) × J × J, cost (z.2.1) (z.2.2) at h
  simpa only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_prod,← mul_sum,mul_assoc] using h

lemma pairCharge (d : Cost) (zero : ∀ x, d x x = 0) (X : I × J → ℕ) (i j : I) :
    Fintype.card J * (Fintype.card J * ∑ s : I → J, d (X (i,s i)) (X (j,s j))) ≤
      Fintype.card (I → J) * ∑ a, ∑ b, d (X (i,a)) (X (j,b)) := by
  by_cases e : i = j
  · subst j
    simp [zero]
  exact (averagePair i j e (fun a b => d (X (i,a)) (X (j,b)))).le

lemma copyColumn (d : Cost) (zero : ∀ x, d x x = 0) (X : I × J → ℕ) :
    Fintype.card J * (Fintype.card J * ∑ s : I → J, column d (fun i => X (i,s i))) ≤
    Fintype.card (I → J) * column d X := by
  unfold column
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (I → J))) (t := (univ : Finset I))]
  simp only [Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro i _
  rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset I))]
  apply sum_le_sum
  intro j _
  simpa only [mul_sum] using pairCharge d zero X i j

theorem copyLower {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (d : Cost) (zero : ∀ x, d x x = 0) (w : I → Word)
    (v : ℕ) (opt : floorCost d w v) :
    floorCost d (fun z : I × J => w z.1) (Fintype.card J * Fintype.card J * v) := by
  intro n A
  let R := fun (s : I → J) i => A (i,s i)
  apply le_of_mul_le_mul_left _ (Fintype.card_pos (α := I → J))
  have lower : Fintype.card (I → J) * v ≤ ∑ s, total d (R s) := by
    simpa using sum_le_sum (s := (univ : Finset (I → J))) (fun s _ => opt n (R s))
  calc
    _ = Fintype.card J * (Fintype.card J * (Fintype.card (I → J) * v)) := by ring
    _ ≤ Fintype.card J * (Fintype.card J * ∑ s, total d (R s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower)
    _ ≤ _ := by
      unfold total
      rw [sum_comm]
      simp only [mul_sum]
      apply sum_le_sum
      intro c _
      simpa only [mul_sum] using copyColumn d zero (fun z => (A z).x c)

theorem copyUpper {I : Type} [Fintype I] (J : Type) [Fintype J]
    (d : Cost) {w : I → Word} {n : ℕ} (A : ∀ i, Row (w i) n) :
    total d (w := fun z : I × J => w z.1) (fun z => A z.1) =
      Fintype.card J * Fintype.card J * total d A := by
  unfold total
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  simp only [column,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,← mul_sum]
  ring

end RepeatSP
