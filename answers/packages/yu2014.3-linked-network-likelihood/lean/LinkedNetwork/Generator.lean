module

public import LinkedNetwork.Absorb

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

variable {n b : ℕ}

/-- `lem:clock` The proposal intensity is explicit and strictly positive for any finite token set. -/
theorem Proof.clock_rate {n b : ℕ} (D : Scheme n b) :
    clock D = ((n:ℝ)+1)*D.refresh + n^2 + n * (∑ g, D.gap g) ∧ 0 < clock D := by
  refine ⟨?_,clock_pos _⟩
  simp only [clock,Event,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.card_unit,Fintype.card_prod,Nat.cast_mul,Nat.cast_one,
    rate, sum_const, card_univ, Letter, Fintype.card_fin,nsmul_eq_mul]
  ring

lemma gain_ite (F : State n → ℝ) (S T : State n) (q : Prop) [Decidable q] :
    F (if q then T else S) - F S = gain F S q T := by
  by_cases h : q <;> simp [gain,h]

/-- `thm:generator` Uniformization gives exactly the coalescence, break and nucleotide refresh generator. -/
theorem Proof.generator_identity {n b : ℕ} (D : Scheme n b) (f : Place → Prop)
    (F : State n → ℝ) (S : State n) :
    clock D * (jump D f F S - F S) = generator D f F S := by
  have e : clock D * jump D f F S = ∑ z, rate D z * F (event D f z S) :=
    mul_div_cancel₀ _ (clock_pos D).ne'
  rw [mul_sub,e,clock,Finset.sum_mul,← sum_sub_distrib]
  simp only [← mul_sub,Event,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique,event,rate,gain_ite,sub_self,mul_zero,zero_add,one_mul,generator,add_assoc]

end
end LinkedNetwork
