module
public import GapCut.Price
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

variable {V E A : Type} [Fintype V] [Fintype E] (x y : V → A) (u v : E → V)

variable {b m : ℕ} (p : Slot V E b m → ℕ)

theorem separate (d i j : ℕ) (a c : Bool) (h : i < j) :
    shift d a i < shift d c j := by
  have t := Nat.mul_le_mul_left (d+1) h
  change (d+1)*(i+1) ≤ _ at t
  rw [Nat.mul_succ] at t
  unfold shift marker
  split_ifs <;> omega

theorem unique (d : ℕ) (hd : 0 < d) (i j : ℕ) (a c : Bool) :
    shift d a i = shift d c j ↔ i = j ∧ a = c := by
  constructor
  · intro t
    have eq : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim ((separate d i j a c h).ne t)
      · exact h
      exact False.elim ((separate d j i c a h).ne t.symm)
    subst j
    cases a <;> cases c <;> simp [shift,hd.ne'] at t ⊢
  rintro ⟨rfl,rfl⟩
  rfl

omit [Fintype V] [Fintype E] in
theorem different (ne : ∀ e, u e ≠ v e) (i : Slot V E b m) : src u i ≠ dst v i := by
  rcases i with ⟨e,k⟩ | ⟨i,k⟩ <;> simp [src,dst,ne]

theorem weights :
    (∑ i : Slot V E b m, eqv (Sum.elim x y (src u i)) (Sum.elim x y (dst v i))) =
      b*uncut u v x + m*collide x y := by
  simp only [Slot,Fintype.sum_sum_type,Fintype.sum_prod_type,src,dst,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,uncut,collide,mul_sum]

theorem mismatch (ne : ∀ e, u e ≠ v e) (col : A → ℕ → ℕ) :
    b*uncut u v x + m*collide x y ≤ letters x y u v p col := by
  rw [← weights]
  unfold letters
  apply sum_le_sum
  intro i _
  apply le_trans _ (single_le_sum (f := fun j => hits x y u v p col i j)
    (fun j _ => by unfold hits eqv; split_ifs <;> norm_num) (mem_univ i))
  simp only [hits, ite_eq_right (different u v ne i)]
  unfold eqv
  split_ifs <;> norm_num
  grind

theorem shifted (ne : ∀ e, u e ≠ v e) (inj : Function.Injective p)
    (d : ℕ) (hd : 0 < d) (r t : V → Bool) :
    letters r t u v p (shift d) = b*uncut u v r + m*collide r t := by
  rw [← weights]
  unfold letters
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp [hits,different u v ne i,eqv,unique d hd]
  · intro j _ h
    have h' : p i ≠ p j := fun a => h (inj a.symm)
    simp [hits,eqv,unique d hd,h']
  simp

end GapCut
