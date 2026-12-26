module
public import WindowEntropy.Defs

/-! Cross correlation of coprime periodic binary words at arbitrary offsets. -/
@[expose] public noncomputable section
namespace WindowEntropy
open Finset

@[simp] theorem abs_signal (p t : ℕ) : |signal p t| = 1 := by simp [signal]
theorem sq_signal (p t : ℕ) : signal p t * signal p t = 1 := by
  rw [←sq,←sq_abs,abs_signal]; norm_num

theorem alternates (p : ℕ) : |∑ i : Fin p, (-1:ℝ)^(i:ℕ)| ≤ 1 := by
  have aux : ∀ n : ℕ, (∑ i ∈ range n, (-1:ℝ)^i) = (1-(-1:ℝ)^n)/2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [Fin.sum_univ_eq_sum_range,aux]
  have h : |(-1:ℝ)^p| = 1 := by simp
  have r := abs_le.mp h.le
  rw [abs_le]; constructor <;> linarith

theorem correlation_period (p q a b : ℕ) (hp : 0<p) (hq : 0<q) (co : p.Coprime q) :
    |∑ i ∈ range (p*q), signal p (a+i)*signal q (b+i)| ≤ 1 := by
  let f : Fin (p*q) → Fin p × Fin q := fun i =>
    (⟨(a+i.val)%p,Nat.mod_lt _ hp⟩,⟨(b+i.val)%q,Nat.mod_lt _ hq⟩)
  have inj : Function.Injective f := by
    intro i j he
    have r : a+i.val ≡ a+j.val [MOD p] := congrArg (fun z : Fin p × Fin q => (z.1:Fin p).val) he
    have s : b+i.val ≡ b+j.val [MOD q] := congrArg (fun z : Fin p × Fin q => (z.2:Fin q).val) he
    have t : i.val ≡ j.val [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) r,
       Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) s⟩
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using t)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp⟩)
  have eq : (∑ i ∈ range (p*q), signal p (a+i)*signal q (b+i)) =
      (∑ i : Fin p, (-1:ℝ)^(i:ℕ)) * ∑ j : Fin q, (-1:ℝ)^(j:ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    trans ∑ ij : Fin p × Fin q, (-1:ℝ)^ij.1.val * (-1:ℝ)^ij.2.val
    · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [Fintype.sum_prod_type,sum_mul]
    simp only [mul_sum]
  rw [eq,abs_mul]
  exact (mul_le_mul (alternates p) (alternates q) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem correlation (p q a b n : ℕ) (hp : 0<p) (hq : 0<q) (co : p.Coprime q) :
    |∑ i ∈ range n, signal p (a+i)*signal q (b+i)| ≤ (n:ℝ)/(p*q)+p*q := by
  have pos : 0 < (p:ℝ)*q := by positivity
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h : n < p*q
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      simp only [abs_mul,abs_signal,mul_one,sum_const,card_range,nsmul_eq_mul]
      have e : (n:ℝ) < p*q := by exact_mod_cast h
      linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) n) pos.le]
    have he : n = p*q+(n-p*q) := by omega
    have aux := ih (n-p*q) (by have := Nat.mul_pos hp hq; omega) (a+p*q) (b+p*q)
    have u := correlation_period p q a b hp hq co
    conv_lhs => rw [he,sum_range_add]
    simp only [←Nat.add_assoc] at *
    refine (abs_add_le _ _).trans ((add_le_add u aux).trans ?_)
    rw [Nat.cast_sub (by omega),Nat.cast_mul,sub_div,div_self pos.ne']
    linarith

theorem short_correlation (p q a b n T : ℕ) (δ : ℝ) (hp : 0<p) (hq : 0<q)
    (co : p.Coprime q) (hn : n≤T) (small : 1/((p:ℝ)*q) ≤ δ/2)
    (long : (p:ℝ)*q ≤ (δ/2)*T) :
    |∑ i ∈ range n, signal p (a+i)*signal q (b+i)| ≤ δ*T := by
  refine (correlation p q a b n hp hq co).trans ?_
  have h : (n:ℝ) ≤ T := by exact_mod_cast hn
  have r := mul_le_mul small h (by positivity) (by linarith [show (0:ℝ) ≤ 1/(p*q) by positivity])
  rw [div_mul_eq_mul_div,one_mul] at r
  linarith
end WindowEntropy
