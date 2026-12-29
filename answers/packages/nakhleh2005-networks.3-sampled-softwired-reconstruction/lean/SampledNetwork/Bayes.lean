module

public import SampledNetwork.Defs

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section



namespace Bayes
variable {m g : ℕ}

abbrev Column (m : ℕ) := Fin m → Bool
abbrev silent (m : ℕ) : Column m := fun _ => false

def mult (x : Column m) : ℝ := if x = silent m then 1 else 2

def wt (η : ℝ) (x : Column m) := ∏ i, if x i then η else (1 - η)

def trans (m g : ℕ) : Flags m g ≃ (Fin g → Column m) :=
  ⟨fun a j i => a i j,fun a i j => a j i,fun _ => rfl,fun _ => rfl⟩

lemma norm (m : ℕ) (η : ℝ) : ∑ x : Column m, wt η x = 1 := by
  let f (_ : Fin m) (b : Bool) := if b then η else 1 - η
  have sum (i : Fin m) : (∑ b, f i b) = 1 := by simp [f]
  change (∑ x : Column m, ∏ i, f i (x i)) = 1
  rw [← Fintype.prod_sum f]
  simp only [sum,prod_const_one]

lemma one_column (m : ℕ) (η : ℝ) :
    ∑ x : Column m, wt η x * mult x = 2 - (1-η)^m := by
  have e (x : Column m) :
      wt η x * mult x = 2 * wt η x - (if x = silent m then wt η x else 0) := by
    unfold mult
    split <;> ring
  simp only [e,sum_sub_distrib,← mul_sum,norm,sum_ite_eq',mem_univ,ite_true,mul_one]
  simp [wt,silent]

lemma flags_total (m g : ℕ) (η : ℝ) :
    ∑ x : Flags m g, flagMass η x = 1 := by
  let f (_ : Fin g) (x : Column m) := wt η x
  calc
    _ = ∑ y : Fin g → Column m, ∏ j, f j (y j) :=
      Fintype.sum_equiv (trans m g) _ _ (fun _ => prod_comm)
    _ = ∏ j, ∑ x, f j x := (Fintype.prod_sum f).symm
    _ = _ := by simp [f,norm]

lemma total (m g : ℕ) (η : ℝ) :
    ∑ x : Flags m g, flagMass η x * (∏ j, mult (trans m g x j)) = (2 - (1-η)^m)^g := by
  let f (_ : Fin g) (x : Column m) := wt η x * mult x
  calc
    _ = ∑ y : Fin g → Column m, ∏ j, f j (y j) := by
      apply Fintype.sum_equiv (trans m g)
      intro x
      unfold flagMass f
      rw [prod_comm,prod_mul_distrib]
      rfl
    _ = ∏ j, ∑ x, f j x := (Fintype.prod_sum f).symm
    _ = _ := by simp [f,one_column]

lemma count (a : Flags m g)
    (estimate : (Fin m → Fin g → Option Bool) → (Fin g → Bool)) :
    ((univ.filter (fun r => estimate (reveal r a) = r)).card : ℝ) ≤
      ∏ j, mult (trans m g a j) := by
  let off (j : Fin g) := trans m g a j = silent m
  let good (j : Fin g) (b : Bool) := off j → b = false
  let valid := univ.filter fun r : Fin g → Bool => ∀ j, good j (r j)
  let code (r : Fin g → Bool) (j : Fin g) := if off j then false else r j
  have le : (univ.filter (fun r => estimate (reveal r a) = r)).card ≤ valid.card := by
    apply card_le_card_of_injOn code
    · intro r _
      exact mem_filter.mpr ⟨mem_univ _,fun j h => by simp [code,h]⟩
    intro r hr z hz eq
    have same : reveal r a = reveal z a := by
      funext i j
      unfold reveal
      by_cases h : off j
      · have e : a i j = false := congrFun h i
        simp [e]
      have f : r j = z j := by simpa [code,h] using congrFun eq j
      rw [f]
    exact (mem_filter.mp hr).2.symm.trans ((congrArg estimate same).trans (mem_filter.mp hz).2)
  refine le_trans (Nat.cast_le.mpr le) ?_
  let t (j : Fin g) (b : Bool) : ℝ := if good j b then 1 else 0
  have col (j : Fin g) : mult (trans m g a j) = ∑ b, t j b := by
    by_cases e : off j
    · simp [mult,t,good,e,show trans m g a j = silent m from e]
    simp [mult,t,good,e,show trans m g a j ≠ silent m from e]
  simp only [col,Fintype.prod_sum t]
  have each (r : Fin g → Bool) :
      (∏ j, t j (r j)) = if ∀ j, good j (r j) then (1:ℝ) else 0 := by
    simp [t,prod_boole]
  simp only [each,sum_boole]
  exact le_rfl

lemma average {η : ℝ} (hη : 0 < η ∧ η ≤ 1 / 2)
    (estimate : (Fin m → Fin g → Option Bool) → (Fin g → Bool)) :
    ∑ r : Fin g → Bool,
      eventMass (flagMass η) (fun a => estimate (reveal r a) = r) ≤ (2 - (1-η)^m)^g := by
  simp only [eventMass,sum_filter]
  rw [sum_comm,← total]
  refine sum_le_sum fun a _ => ?_
  have pos : 0 ≤ flagMass η a := by
    apply prod_nonneg
    intro i _
    apply prod_nonneg
    intro j _
    split <;> linarith [hη.1,hη.2]
  let S := univ.filter (fun x => estimate (reveal x a) = x)
  calc
    _ = ∑ _ ∈ S, flagMass η a := by
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases eq : estimate (reveal x a) = x <;> simp [eq]
    _ = flagMass η a * S.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (count a estimate) pos

end Bayes

namespace Proof

/-- Theorem `thm:bits`. A minimax bound for the experiment with independent rare revelations. -/
theorem unrevealed_bits_lower (m g : ℕ) (η : ℝ) (hη : 0 < η ∧ η ≤ 1 / 2)
    (estimate : (Fin m → Fin g → Option Bool) → (Fin g → Bool)) :
    ∃ bits : Fin g → Bool,
      eventMass (flagMass η) (fun flags => estimate (reveal bits flags) = bits)
        ≤ (1 - (1 - η) ^ m / 2) ^ g := by
  by_contra! bad
  have e := (sum_lt_sum_of_nonempty univ_nonempty (fun r _ => bad r)).trans_le
    (Bayes.average hη estimate)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,← mul_pow] at e
  exact lt_irrefl _ (by
    rw [show 2 * (1 - (1 - η)^m / 2) = 2 - (1 - η)^m by ring] at e
    exact e)

end Proof

end

end SampledNetwork
