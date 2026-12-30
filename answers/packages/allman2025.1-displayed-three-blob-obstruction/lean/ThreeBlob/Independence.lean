module

public import ThreeBlob.Identification
public import ThreeBlob.Triangle

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

variable [Fintype V]

/-- `lem:starcov` Disjoint choice coordinates give zero covariance by an involution. -/
theorem product_covariance (χ : V → Port) (hij : i ≠ j)
    (X Y : (V → Bool) → ℝ)
    (hx : ∀ s t, (∀ w, χ w = i → s w = t w) → X s = X t)
    (hy : ∀ s t, (∀ w, χ w = j → s w = t w) → Y s = Y t)
    (g : V → ℝ) : covariance (switchingWeight g) X Y = 0 := by
  let S := V → Bool
  let m := fun (s t : S) (x : V) => if χ x = j then t x else s x
  let d := fun (p : S × S) => (m p.1 p.2,m p.2 p.1)
  have hd : Function.Involutive d := by
    intro p
    apply Prod.ext <;> funext x <;> by_cases h : χ x = j <;> simp [d,m,h]
  let w := switchingWeight g
  have hw (s t : S) : w s * w t = w (m s t) * w (m t s) := by
    unfold w switchingWeight
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro x _
    by_cases h : χ x = j
    · simp [m,h,mul_comm]
    simp [m,h]
  unfold covariance
  apply sub_eq_zero.mpr
  calc
    _ = ∑ p : S × S, (w p.1 * (X p.1 * Y p.1)) * w p.2 := by
      rw [sum_product_factor (fun p => w p * (X p * Y p)) w, switching_normalized, mul_one]
      rfl
    _ = ∑ p : S × S, (w p.1 * X p.1) * (w p.2 * Y p.2) := by
      apply Fintype.sum_equiv (hd.toPerm d)
      rintro ⟨s,t⟩
      change (w s * (X s * Y s)) * w t = (w (m s t) * X (m s t)) * (w (m t s) * Y (m t s))
      rw [← hx s (m s t) (fun x he => by simp [m,he,hij]),
          ← hy s (m t s) (fun x he => by simp [m,he])]
      linear_combination X s * Y s * hw s t
    _ = _ := sum_product_factor (fun p => w p * X p) (fun p => w p * Y p)

/-- `lem:starcov` All off-diagonal covariances vanish at a trivial center. -/
theorem star_covariance [Fintype E] (hs : N.Star) (hij : i ≠ j) (g : V → ℝ)
    (l : E → ℝ) : N.cov (switchingWeight g) l i j = 0 := by
  obtain ⟨χ,hχ⟩ := locality hs
  have he (a : Port) (s t : V → Bool) (h : ∀ w, χ w = a → s w = t w) :
      N.Length l s a = N.Length l t a := by
    have hu : N.ArmEdges s a = N.ArmEdges t a := by
      ext e
      simp [ArmEdges,hχ _ _ _ h e]
    rw [Length,Length,hu]
  exact product_covariance χ hij _ _ (he i) (he j) g

end Network

end ThreeBlob
