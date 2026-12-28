module
public import HeterotachyAlignment.Defs

@[expose] public noncomputable section
namespace HeterotachyAlignment
open Finset

theorem sister_match (a : Fin 20) (u v : ℝ) :
    (∑ y : Fin 20, kernel (fun _ => 1/20) u a y * kernel (fun _ => 1/20) v a y) =
    1/20 + 19/20 * u * v := by
  have term (y : Fin 20) :
      kernel (fun _ => 1/20) u a y * kernel (fun _ => 1/20) v a y =
      ((1-u)*(1-v))/400 + if a = y then (u+v+18*u*v)/20 else 0 := by
    by_cases h : a = y <;> simp [kernel, centered, h] <;> ring
  simp_rw [term]
  rw [sum_add_distrib]
  simp
  ring

theorem block_covariance (u δ : ℝ) (hd : 0 < δ) :
    let m := fun i j => 1/20 + 19/20 * (u + δ * bitSign i) * (u + δ * bitSign j)
    let avg := (∑ i, ∑ j, m i j) / 4
    let cov := (∑ i, ∑ j, (m i j)^2) / 4 - avg^2
    avg = 1/20 + 19/20 * u^2 ∧
      cov = (19/20)^2 * (2*u^2*δ^2 + δ^4) ∧ 0 < cov := by
  intro m avg cov
  have e : cov = (19/20)^2 * (2*u^2*δ^2 + δ^4) := by
    simp [cov, avg, m, bitSign]
    ring
  refine ⟨?_, e, e.symm ▸ ?_⟩
  · simp [avg, m, bitSign]
    ring
  · positivity

end HeterotachyAlignment
