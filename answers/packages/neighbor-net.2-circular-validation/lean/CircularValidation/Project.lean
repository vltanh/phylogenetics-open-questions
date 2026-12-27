module

public import CircularValidation.Least

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

variable {g h v' y' : Distance n}


def along (f g : Distance n) (t : ℝ) : Distance n :=
  fun i j => (1-t)*f i j + t*g i j

lemma along_circ (hf : circular f) (hg : circular g) (a : 0 ≤ ε) (b : ε ≤ 1) :
    circular (along f g ε) := by
  obtain ⟨w,s,rfl⟩ := hf
  obtain ⟨z,v,rfl⟩ := hg
  refine ⟨fun p => (1-ε)*w p + ε*z p,fun p y =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr b) (s _ y)) (mul_nonneg a (v _ y)),?_⟩
  funext i j
  simp only [along,reconstruct,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

def changeSum (d f g : Distance n) :=
  ∑ p ∈ chords n, (f p.1 p.2 - d p.1 p.2) * (g p.1 p.2 - f p.1 p.2)

lemma along_value (f g d : Distance n) (t : ℝ) :
    squareLoss (along f g t) d =
    squareLoss f d + 2*t * changeSum d f g + t^2 * squareLoss g f := by
  simp only [squareLoss,along,changeSum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

lemma fitting.sign (k : fitting d f) (a : circular g) : 0 ≤ changeSum d f g := by
  by_contra! u
  have y := loss_nn g f
  let t := min 1 ((-changeSum d f g) / (squareLoss g f + 1))
  have p : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr u) (by linarith))
  have j : t * (squareLoss g f + 1) ≤ -changeSum d f g :=
    (le_div_iff₀ (by linarith : 0 < squareLoss g f + 1)).mp (min_le_right _ _)
  have m := k.2 _ (along_circ k.1 a p.le (min_le_left _ _))
  rw [along_value] at m
  have d : 2*changeSum d f g + t*squareLoss g f < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg p d]

lemma fitting.pyth (k : fitting d f) (a : circular g) :
    squareLoss f d + squareLoss g f ≤ squareLoss g d := by
  have m := along_value f g d 1
  have q : along f g 1 = g := by funext i j; simp [along]
  rw [q] at m
  linarith [k.sign a]

lemma contract_expansion (d o f g : Distance n) :
    squareLoss d o = squareLoss f g + 2 * changeSum d f g + 2 * changeSum o g f +
      squareLoss (d - f) (o - g) := by
  simp only [squareLoss,changeSum,Pi.sub_apply,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-- `thm:nonexp` The fitted distance is unique and the projection is nonexpansive. -/
theorem Proof.fit_stability {n : ℕ} (d o f g : Distance n) (hd : fitting d f) (ho : fitting o g) :
    squareLoss f g ≤ squareLoss d o ∧ (d = o → f = g) := by
  have t : squareLoss f g ≤ squareLoss d o := by
    rw [contract_expansion d o f g]
    linarith [hd.sign ho.1,ho.sign hd.1,loss_nn (d-f) (o-g)]
  refine ⟨t,?_⟩
  rintro rfl
  have y : squareLoss d d = 0 := by simp [squareLoss]
  rw [y] at t
  funext i j
  have k := dis_loss hd.1.dis ho.1.dis t i j
  simpa [sub_eq_zero] using k

end
end CircularValidation
