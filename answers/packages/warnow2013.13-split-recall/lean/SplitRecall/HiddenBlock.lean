module

public import SplitRecall.Address

open scoped Classical

@[expose] public section

namespace SplitRecall.Latent

open Finset



variable {h : ℕ} {A : Type*}


noncomputable def blockWeight (P : A → A → ℝ) (z : A) (x : Address h → A) :=
  ∏ j, P (above z x j) (x j)

noncomputable def hiddenBlock (P : A → A → ℝ) (z : A) (y : Block A h) (x : Address h → A) :=
  if x ∘ bottom = y then blockWeight P z x else 0

theorem weight_parts (P : A → A → ℝ) (z : A) (x : Address (h+1) → A) :
    blockWeight P z x = P z (x (top _)) *
      (blockWeight P (x (top _)) (x ∘ prepend false) *
       blockWeight P (x (top _)) (x ∘ prepend true)) := by
  unfold blockWeight
  rw [← (idxEquiv h).prod_comp (fun j => P (above z x j) (x j)),
    Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique]
  change P z (x (top _)) * ((∏ j, P (above z x (prepend false j)) (x (prepend false j))) *
    (∏ j, P (above z x (prepend true j)) (x (prepend true j)))) = _
  simp only [above_prepend,Function.comp_apply]

theorem tips_parts (y : Block A (h+1)) (x : Address (h+1) → A) :
    x ∘ bottom = y ↔
    (x ∘ prepend false) ∘ bottom = (halves A h y).1 ∧
    (x ∘ prepend true) ∘ bottom = (halves A h y).2 := by
  rw [← (halves A h).injective.eq_iff,Prod.ext_iff]
  have l : (halves A h (x ∘ bottom)).1 = (x ∘ prepend false) ∘ bottom := by
    funext i
    apply congrArg x
    exact congrArg (Sigma.mk (Fin.last _)) (Fin.ext (zero_add i.val).symm)
  have r : (halves A h (x ∘ bottom)).2 = (x ∘ prepend true) ∘ bottom := by
    funext i; rfl
  rw [l,r]

theorem block_parts (P : A → A → ℝ) (z : A) (y : Block A (h+1)) (x : Address (h+1) → A) :
    hiddenBlock P z y x = P z (x (top _)) *
      (hiddenBlock P (x (top _)) (halves A h y).1 (x ∘ prepend false) *
       hiddenBlock P (x (top _)) (halves A h y).2 (x ∘ prepend true)) := by
  unfold hiddenBlock
  simp only [tips_parts,weight_parts]
  split_ifs <;> simp_all

def unitEquiv : Address 0 ≃ Unit :=
  { toFun := fun _ => ()
    invFun := fun _ => top _
    left_inv := by
      rintro ⟨⟨_|d,k⟩,⟨_|i,g⟩⟩
      · rfl
      · change i+1 < 1 at g; omega
      all_goals omega
    right_inv := fun _ => rfl }

noncomputable def pieces (h : ℕ) (A : Type*) :
    (Address (h+1) → A) ≃ A × (Address h → A) × (Address h → A) :=
  ((Equiv.arrowCongr (idxEquiv h).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.funUnique Unit _) (Equiv.sumArrowEquivProdArrow _ _ _))

variable [Fintype A]

theorem block_sum (P : A → A → ℝ) (z : A) (y : Block A h) :
    mix (P z) (blockLaw P h) y = ∑ x, hiddenBlock P z y x := by
  induction h generalizing z with
  | zero =>
    let e : (Address 0 → A) ≃ A :=
      (Equiv.arrowCongr unitEquiv (Equiv.refl _)).trans (Equiv.funUnique Unit _)
    unfold mix
    symm
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have f : x ∘ bottom = fun _ : Fin (2^0) => e x := by
      funext i
      apply congrArg x
      exact unitEquiv.injective rfl
    rw [hiddenBlock,blockLaw,f,blockWeight,← unitEquiv.symm.prod_comp
      (fun j => P (above z x j) (x j)),Fintype.prod_unique]
    simp only [eq_comm (a := y)]
    split <;> simp
    rfl
  | succ h ih =>
    unfold mix
    simp only [blockLaw,pairLaw,ih]
    let f := fun z : A => hiddenBlock P z (halves A h y).1
    let g := fun z : A => hiddenBlock P z (halves A h y).2
    symm
    calc
      _ = ∑ w : A × (Address h → A) × (Address h → A),
            P z w.1 * (f w.1 w.2.1 * g w.1 w.2.2) := by
              exact Fintype.sum_equiv (pieces h A) _ _ (block_parts P z y)
      _ = _ := by
        simp only [Fintype.sum_prod_type,f,g,sum_mul]
        simp only [mul_sum]

end SplitRecall.Latent
