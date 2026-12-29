module

public import WickedForests.Pigeonhole

set_option autoImplicit false

@[expose] public noncomputable section

open Finset Filter
open scoped BigOperators Topology
namespace WickedForests.Grid
variable {σ : Type} [DecidableEq σ]

open Polynomial

def Form.slice (p : Form σ) (x : σ → ℝ) (i : σ) : Polynomial ℝ :=
  p.value (fun j => if j = i then X else C (x j))

theorem Form.eval_slice (p : Form σ) (x : σ → ℝ) (i : σ) (t : ℝ) :
    Polynomial.eval t (p.slice x i) = p.value (Function.update x i t) := by
  induction p with
  | const a => simp [slice, value]
  | var j => by_cases h : j = i <;> simp [slice,value,h]
  | add p q hp hq => exact (eval_add ..).trans (congrArg₂ (· + ·) hp hq)
  | mul p q hp hq => exact (eval_mul ..).trans (congrArg₂ (· * ·) hp hq)

theorem Form.degree_slice (p : Form σ) (x : σ → ℝ) (i : σ) :
    (p.slice x i).natDegree ≤ p.degree := by
  induction p with
  | const a => simp [slice, value]
  | var j => by_cases h : j = i <;> simp [slice,value,degree,h]
  | add p q hp hq => exact (natDegree_add_le ..).trans (max_le_max hp hq)
  | mul p q hp hq => exact natDegree_mul_le.trans (Nat.add_le_add hp hq)

omit [DecidableEq σ] in
theorem Form.value_cast (p : Form σ) (x : σ → ℤ) :
    p.value (fun i => (x i:ℝ)) = ((p.value x:ℤ):ℝ) := by
  induction p <;> simp_all [value]

variable [Fintype σ]

/-- Grid polynomial interpolation, one coordinate at a time. -/
theorem grid_zero {d : ℕ} (f : (σ → ℝ) → ℝ)
    (slices : ∀ x i, ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
      ∀ t, Polynomial.eval t p = f (Function.update x i t))
    (zero : ∀ g : σ → Fin (d+1), f (fun i => ((g i).val:ℝ)) = 0) : ∀ x, f x = 0 := by
  suffices h : ∀ s : Finset σ, ∀ x : σ → ℝ,
      (∀ i ∉ s, ∃ a : Fin (d+1), x i = (a.val:ℝ)) → f x = 0 from
    fun x => h univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x grid
    simp at grid
    choose g hg using grid
    rw [show x = _ from _root_.funext hg]
    exact zero g
  | @insert i s _ ih =>
    intro x grid
    obtain ⟨p,hp,he⟩ := slices x i
    have hz : p = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
        (f:=fun a : Fin (d+1) => (a.val:ℝ))
      · intro a b e
        dsimp only at e
        exact Fin.ext (by exact_mod_cast e)
      · intro a
        rw [he]
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          exact ⟨a,by simp⟩
        · rw [Function.update_of_ne e]
          exact grid j (by simp [hj,e])
      · simpa using hp
    simpa [hz] using (he (x i)).symm

theorem dimensions (p : Form σ) : Fintype.card (Nodes p) < Fintype.card (Index p) := by
  let m := Fintype.card σ
  let b := radix p
  let a := Fintype.card (Option σ) * p.degree + 1
  have h : a^m < b := Nat.lt_succ_self _
  have hb : 0 < b := Nat.zero_lt_succ _
  have e : extent p + 1 ≤ a*b := by
    unfold extent a
    change _ * (b * _) + _ ≤ _
    nlinarith
  simp only [Nodes, Index,Fintype.card_fun,Fintype.card_fin, Fintype.card_option]
  calc
    _ ≤ (a*b)^m := Nat.pow_le_pow_left e _
    _ = a^m * b^m := mul_pow ..
    _ < b * b^m := Nat.mul_lt_mul_of_pos_right h (pow_pos hb _)
    _ = _ := (pow_succ' b m).symm

theorem budget_pos (p : Form σ) : 0 < budget p := by
  apply Nat.mul_pos _ (height_pos _)
  exact (Nat.zero_le _).trans_lt (dimensions p)

def polynomialSum (p : Form σ) (c : Index p → ℤ) (x : σ → ℝ) :=
  ∑ e, (c e:ℝ) * ∏ j, ((jet p j).value x) ^ (e j).val

/-- A bounded integral relation between the value and all partials. -/
theorem jet_relation (p : Form σ) :
    ∃ c : Index p → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |c i| ≤ (height (samples p):ℤ)) ∧
      ∀ x, polynomialSum p c x = 0 := by
  obtain ⟨c,nonzero,bound,vanish⟩ := relation (samples p) (dimensions p)
  refine ⟨c,nonzero,bound,grid_zero (d:=extent p) _ ?_ ?_⟩
  · intro x i
    let term (e : Index p) :=
      C (c e:ℝ) * ∏ j, ((jet p j).slice x i) ^ (e j).val
    refine ⟨∑ e, term e, ?_, ?_⟩
    · apply natDegree_sum_le_of_forall_le
      intro e _
      apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      apply (natDegree_prod_le ..).trans
      have each (j : Option σ) :
          (((jet p j).slice x i) ^ (e j).val).natDegree ≤ radix p * p.degree := by
        apply natDegree_pow_le.trans
        apply Nat.mul_le_mul (e j).isLt.le
        apply (Form.degree_slice ..).trans
        cases j with
        | none => exact le_rfl
        | some j => exact p.degree_derivative j
      simpa [extent] using sum_le_card_nsmul univ _ _ (fun j _ => each j)
    · intro t
      simp [polynomialSum,term,Polynomial.eval_finsetSum,Polynomial.eval_prod,Form.eval_slice]
  · intro g
    have h := congrArg (Int.cast : ℤ → ℝ) (vanish g)
    simpa [polynomialSum,samples,← Form.value_cast] using h

end WickedForests.Grid
