module
public import BranchNoise.Product
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

theorem difference {f : ℝ → ℝ} (hf : Spectrum f) {h : ℝ} (hh : 0 ≤ h) :
    Spectrum (diff h f) := by
  induction hf with
  | @basic a b ha hb =>
    have e : exp (-b*h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    convert Spectrum.basic (mul_nonneg ha (sub_nonneg.mpr e)) hb using 1
    funext x
    simp only [diff]
    rw [mul_add, exp_add]
    ring
  | plus _ _ i j =>
    convert i.plus j using 1
    funext x
    unfold diff
    ring

theorem nonnegative {f : ℝ → ℝ} (hf : Spectrum f) (x : ℝ) : 0 ≤ f x := by
  induction hf with
  | basic ha hb => exact mul_nonneg ha (exp_pos _).le
  | plus _ _ i j => exact add_nonneg i j

theorem shape {f : ℝ → ℝ} (hf : Spectrum f) : Shape f := by
  constructor
  · intro n h x hh _
    apply nonnegative
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply']; exact difference ih hh
  intro x y t _ _
  induction hf with
  | plus _ _ i j => linarith
  | @basic a b ha _ =>
    let u := exp (-b*x/2)
    let v := exp (-b*y/2)
    have hx : exp (-b*x) = u*u := by unfold u; rw [← exp_add]; congr 1; ring
    have hy : exp (-b*y) = v*v := by unfold v; rw [← exp_add]; congr 1; ring
    have hm : exp (-b*((x+y)/2)) = u*v := by unfold u v; rw [← exp_add]; congr 1; ring
    dsimp only
    rw [hx, hy, hm]
    nlinarith only [mul_nonneg ha (sq_nonneg (u-t*v))]

theorem limitShape (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (hg : ∀ n, Shape (g n))
    (lim : ∀ x, 0 ≤ x → Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    Shape f := by
  constructor
  · intro n h x hh hx
    have aux (k : ℕ) : ∀ y : ℝ, 0 ≤ y →
        Tendsto (fun i => (diff h)^[k] (g i) y) atTop (𝓝 ((diff h)^[k] f y)) := by
      induction k with
      | zero => exact lim
      | succ k ih =>
        intro y hy
        simp only [Function.iterate_succ_apply', diff]
        exact (ih y hy).sub (ih (y+h) (by linarith))
    exact ge_of_tendsto (aux n x hx) (Eventually.of_forall fun i => (hg i).1 n h x hh hx)
  intro x y t hx hy
  exact le_of_tendsto_of_tendsto
    ((lim ((x+y)/2) (by linarith)).const_mul (2*t))
    ((lim x hx).add ((lim y hy).const_mul (t^2)))
    (Eventually.of_forall fun i => (hg i).2 x y t hx hy)

theorem decrease (f : ℝ → ℝ) (hf : Shape f) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    f y ≤ f x := by
  have a := hf.1 1 (y-x) x (by linarith) hx
  simpa [diff] using a

end BranchNoise
