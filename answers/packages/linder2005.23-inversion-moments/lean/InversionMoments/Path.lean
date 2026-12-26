module

public import InversionMoments.Poisson

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


variable {n L : ℕ}

theorem expected_add (x : ℝ) (eta zeta : Fin L → ℝ) :
    expectedMoment x (eta+zeta) = expectedMoment x eta * expectedMoment x zeta := by
  simp only [expectedMoment,intensity,Pi.add_apply,mul_add,sum_add_distrib,neg_add,Real.exp_add]

theorem along_mean (n L k : ℕ) (hn : 0 < n) (f : Order n → ℂ)
    (hf : ∀ j : Fin L, ∀ X, uniformStart (j.val+1) f X =
      ((1 - kernel (j.val+1) (angle n k) / n : ℝ) : ℂ) * f X)
    (arm : List (Fin L → ℝ)) (valid : ∀ eta ∈ arm, ∀ j, 0 ≤ eta j) (X : Order n) :
    along f arm X = (expectedMoment (angle n k) arm.sum : ℂ) * f X := by
  induction arm generalizing X with
  | nil => simp [along,expectedMoment,intensity]
  | cons eta arm ih =>
    have ve := valid eta (by simp)
    have va : ∀ y ∈ arm, ∀ j, 0 ≤ y j := fun y h => valid y (by simp [h])
    have z : ∀ X, randomEvent eta (along f arm) X =
        (rateFactor n k eta : ℂ) * along f arm X := by
      intro U
      rw [funext (ih va),scaled_random,eigen_event k hf,mul_left_comm]
    rw [along,edge,(edge_mean n L k hn eta ve _ z X).tsum_eq,ih va,List.sum_cons,expected_add,
      Complex.ofReal_mul,mul_assoc]

theorem path_moment (n L k : ℕ) (hn : 0 < n) (hl : 2 * L ≤ n)
    (left right : List (Fin L → ℝ)) (X : Order n)
    (hLeft : ∀ eta ∈ left, ∀ j, 0 ≤ eta j)
    (hRight : ∀ eta ∈ right, ∀ j, 0 ≤ eta j) :
    pathMean k left right X = (expectedMoment (angle n k) (left.sum+right.sum) : ℂ) := by
  let a : ℂ := expectedMoment (angle n k) right.sum
  have u (Y : Order n) : along (moment k Y) right X = a * moment k Y X :=
    along_mean n L k hn _ (fun j Z => uniform_second k (j.val+1) hn ⟨by omega,by omega⟩ _ Z)
      _ hRight X
  have v (j : Fin L) (Z : Order n) :
      uniformStart (j.val+1) (fun Y => a * moment k Y X) Z =
        ((1 - kernel (j.val+1) (angle n k) / n : ℝ) : ℂ) * (a * moment k Z X) := by
    have t := uniform_first k (j.val+1) hn ⟨by omega,by omega⟩ Z X
    unfold uniformStart at t ⊢
    rw [← mul_sum,mul_div_assoc,t,mul_left_comm]
  rw [pathMean,funext u,along_mean n L k hn _ v left hLeft,moment_self n k hn,
    expected_add,Complex.ofReal_mul,mul_one]

theorem path_dft (n L : ℕ) (hn : 0 < n) (hl : 2 * L ≤ n)
    (left right : List (Fin L → ℝ)) (X : Order n)
    (hLeft : ∀ eta ∈ left, ∀ j, 0 ≤ eta j)
    (hRight : ∀ eta ∈ right, ∀ j, 0 ≤ eta j) :
    let W := fun k => -Real.log ‖pathMean k left right X‖
    classEstimate n L W = left.sum + right.sum ∧
      totalEstimate n L W = exposure (left.sum + right.sum) := by
  have e : (fun k => -Real.log ‖pathMean k left right X‖) =
      logMeans n (left.sum+right.sum) := by
    funext k
    rw [path_moment n L k hn hl left right X hLeft hRight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < expectedMoment _ _ by exact Real.exp_pos _)]
    rfl
  dsimp only
  rw [e]
  exact ⟨class_reconstruction n L hl _,total_reconstruction n L hl _⟩

end InversionMoments
