module

public import CriticalCensus.Drift

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem draw_integral {d q : ℕ} (M : Channel q) (xs : Level q)
    (f : Level q → Vec d → ℝ) (hf : ∀ ys, Integrable (f ys)) :
    Integrable (fun z => draw M xs (fun ys => f ys z)) ∧
    (∫ z, draw M xs (fun ys => f ys z)) = draw M xs (fun ys => ∫ z, f ys z) := by
  induction xs generalizing f with
  | nil => exact ⟨hf [], rfl⟩
  | cons i xs ih =>
    have h (j : Fin q) := ih (fun ys => f (j :: ys)) fun _ => hf _
    have hi (j : Fin q) := (h j).1.const_mul (M i j)
    simp only [draw]
    refine ⟨integrable_finsetSum _ fun j _ => hi j, ?_⟩
    rw [integral_finsetSum _ fun j _ => hi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (h j).2]

theorem forest_integral {d q : ℕ} (b h : ℕ) (M : Channel q) (xs : Level q)
    (f : Level q → Vec d → ℝ) (hf : ∀ ys, Integrable (f ys)) :
    Integrable (fun z => forest b M h xs (fun ys => f ys z)) ∧
    (∫ z, forest b M h xs (fun ys => f ys z)) = forest b M h xs (fun ys => ∫ z, f ys z) := by
  induction h generalizing xs with
  | zero => exact ⟨hf xs, rfl⟩
  | succ h ih =>
    have hd := draw_integral M (offspring b xs)
      (fun t z => forest b M h t (fun ys => f ys z)) fun t => (ih t).1
    simp only [forest]
    refine ⟨hd.1, hd.2.trans ?_⟩
    exact congrArg (draw M (offspring b xs)) (funext fun t => (ih t).2)

private theorem mixture_integral {d b : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (J : Noise d) (j h : ℕ) (xs : Level (d+1)) (f : Vec d → ℝ)
    (hf : ∀ ys, Integrable (fun z => f z * J (j+h) (counts ys) z)) :
    Integrable (fun z => f z * mixture b M J j h xs z) ∧
    (∫ z, f z * mixture b M J j h xs z) =
      forest b M h xs (fun ys => blur J (j+h) f (counts ys)) := by
  simpa only [forest_scale hM, mixture, blend, blur] using
    forest_integral b h M xs (fun ys z => f z * J (j+h) (counts ys) z) hf

private theorem cell_moment {d : ℕ} {p : Vec d → ℝ} {y : Vec d}
    (hp : balanced p y) (x u : Vec d) :
    Integrable (fun z => dotProduct u (z-x) * p z) ∧
    (∫ z, dotProduct u (z-x) * p z) = dotProduct u y - dotProduct u x := by
  obtain ⟨_, hi, he, h⟩ := hp
  obtain ⟨hj, hzero⟩ := h u
  have e (z : Vec d) : dotProduct u (z-x) * p z =
      dotProduct u (z-y) * p z + (dotProduct u y - dotProduct u x) * p z := by
    rw [← add_mul, dotProduct_sub, dotProduct_sub, sub_add_sub_cancel]
  simp_rw [e]
  refine ⟨hj.fun_add (hi.const_mul _), ?_⟩
  rw [integral_add hj (hi.const_mul _), integral_const_mul, hzero, he, mul_one, zero_add]

theorem mixture_balanced {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π)
    (hD : Cells b H M π θ C J) (j h : ℕ) (hh : H ≤ h)
    (xs : Level (d+1)) (hlen : xs.length = b^j) :
    balanced (mixture b M J j h xs)
      (((dual b M)^h).transpose.mulVec (centered b π j xs)) := by
  have hc (ys : Level (d+1)) : balanced (J (j+h) (counts ys)) (centered b π (j+h) ys) :=
    ((hD _ (hh.trans (Nat.le_add_left h j))).1 (counts ys)).1
  have hp := forest_integral b h M xs (fun ys => J (j+h) (counts ys)) fun ys => (hc ys).2.1
  refine ⟨?_, hp.1, hp.2.trans ?_, ?_⟩
  · intro z
    rw [mixture, blend, ← forest_const hM b h xs 0]
    exact forest_mono hM b h xs fun ys _ => (hc ys).1 z
  · have he (ys : Level (d+1)) : (∫ z, J (j+h) (counts ys) z) = 1 := (hc ys).2.2.1
    simp only [he, forest_const hM]
  · intro u
    let μ := ((dual b M)^h).transpose.mulVec (centered b π j xs)
    have hm (ys : Level (d+1)) := cell_moment (hc ys) μ u
    have hi := mixture_integral (b := b) hM J j h xs (fun z => dotProduct u (z-μ))
      fun ys => (hm ys).1
    refine ⟨hi.1, hi.2.trans ?_⟩
    have he (ys : Level (d+1)) : blur J (j+h) (fun z => dotProduct u (z-μ)) (counts ys) =
        dotProduct u (centered b π (j+h) ys) - dotProduct u μ := (hm ys).2
    simp only [he, forest_sub, forest_const hM, block_mean hb hM hπ j h xs hlen, μ, sub_self]

theorem mixture_test {d b H : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    {θ C : ℝ} {J : Noise d} (hM : Stochastic M) (hD : Cells b H M π θ C J)
    (j h : ℕ) (hh : H ≤ h) (xs : Level (d+1)) {f : Vec d → ℝ} (hf : box f)
    (hm : Measurable f) :
    forest b M h xs (fun ys => blur J (j+h) f (counts ys)) =
      ∫ z, f z * mixture b M J j h xs z := by
  refine (mixture_integral (b := b) hM J j h xs f ?_).2.symm
  intro ys
  have hi := ((hD _ (hh.trans (Nat.le_add_left h j))).1 (counts ys)).1.2.1
  refine hi.bdd_mul hm.aestronglyMeasurable (c := 1) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (hf z).1]
  exact (hf z).2

end CriticalCensus
