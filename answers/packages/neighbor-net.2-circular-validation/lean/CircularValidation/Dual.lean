module

public import CircularValidation.Norm

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

variable {g h v' y' : Distance n}


def product (f g : Distance n) := ∑ x ∈ chords n, f x.1 x.2 * g x.1 x.2

lemma product_pos (b : dualFeasible h) (k : circular g) : 0 ≤ product h g := by
  obtain ⟨w,s,rfl⟩ := k
  simp only [product,reconstruct,mul_sum]
  rw [sum_comm]
  refine sum_nonneg ?_
  intro p j
  have t : 0 ≤ w p * product h (splitDistance p) := mul_nonneg (s _ j) (b _ j)
  apply t.trans_eq
  rw [product,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma dual_expand (o g h : Distance n) :
    dualGap o g h = squareLoss g o + squareLoss h 0 + 2*product h o := by
  simp only [dualGap,squareLoss,product,mul_sum,← sum_add_distrib,Pi.zero_apply]
  exact sum_congr rfl (fun _ _ => by ring)

lemma dual_nn (b : dualFeasible h) (k : circular g) (o : Distance n) :
    0 ≤ dualGap o g h := by
  have t : dualGap o g h = squareLoss (g-o) h + 2*product h g := by
    simp only [dualGap,squareLoss,product,mul_sum,← sum_add_distrib,Pi.sub_apply]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [t]
  exact add_nonneg (loss_nn _ _) (mul_nonneg (by norm_num) (product_pos b k))

lemma add_split (k : circular g) (m : p ∈ chords n) : circular (g + splitDistance p) := by
  obtain ⟨w,s,rfl⟩ := k
  refine ⟨fun x => w x + if x = p then 1 else 0,fun x t =>
    add_nonneg (s _ t) (by split <;> simp),?_⟩
  funext i j
  simp [reconstruct,add_mul,sum_add_distrib,ite_mul,m]

/-- `thm:dual` A dual witness bounds optimization error and exact fits have a zero-gap witness. -/
theorem Proof.dual_certificate {n : ℕ} (o f : Distance n) (a : fitting o f) :
    (∀ g z : Distance n, circular g → dualFeasible z →
      squareLoss g f ≤ dualGap o g z) ∧
    dualFeasible (f-o) ∧ dualGap o f (f-o) = 0 := by
  refine ⟨?_,?_⟩
  · intro g z w r
    have k := dual_nn r a.1 o
    rw [dual_expand] at k ⊢
    linarith [a.pyth w]
  have y : dualFeasible (f-o) := by
    intro p j
    simpa only [changeSum,Pi.add_apply,Pi.sub_apply,add_sub_cancel_left] using a.sign (add_split a.1 j)
  refine ⟨y,le_antisymm ?_ (dual_nn y a.1 o)⟩
  have t := a.sign (zero_in n)
  have k : dualGap o f (f-o) = -2 * changeSum o f 0 := by
    simp only [dualGap,changeSum,Pi.sub_apply,Pi.zero_apply,mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [k];linarith

lemma within.loss (e : within ε d o) : squareLoss d o ≤ (chords n).card * ε^2 := by
  have k : squareLoss d o ≤ ∑ _x ∈ chords n, ε^2 := by
    exact sum_le_sum fun p _ => by
      have j := e p.1 p.2
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) j 2
  simpa using k

/-- `thm:trial` A displayed feasible graph gets a population NNLS band even if its order is misspecified. -/
theorem Proof.trial_interval {n : ℕ} (d o f g z : Distance n) (ε : ℝ)
    (e : within ε o d) (y : isDissimilarity d) (b : isDissimilarity o) (a : fitting d f) (k : circular g)
    (h : dualFeasible z) (p : Chord n) (u : p ∈ chords n) :
    |coefficient g p - coefficient f p| ≤ fitRadius ε o g z := by
  obtain ⟨v,j⟩ := Proof.fit_exists o b
  have s := Real.abs_le_sqrt (((Proof.coefficient_norm _ _ (reflect_dis b j.1.dis)
    (reflect_dis y a.1.dis) p u).trans (reflect_le j a)).trans e.loss)
  rw [reflect_coef,reflect_coef] at s
  have t := Real.abs_le_sqrt ((Proof.coefficient_norm _ _ k.dis j.1.dis p u).trans
    ((Proof.dual_certificate o v j).1 g z k h))
  unfold fitRadius
  exact (abs_sub_le _ (coefficient v p) _).trans (by
    rcases le_total (coefficient f p) (coefficient v p) with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      linarith [abs_le.mp s,abs_le.mp (e.coeff p)]
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith [abs_le.mp s,abs_le.mp (e.coeff p)])

end
end CircularValidation
