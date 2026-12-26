module
public import BranchNoise.Cross
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

theorem telescope (v : ℕ → ℝ) (m : ℕ) (e : ℝ)
    (step : ∀ j, j < m → |v (j+1) - v j| ≤ e) :
    |v m - v 0| ≤ m*e := by
  induction m with
  | zero => simp
  | succ k ih =>
    have c := ih (fun j hj => step j (by omega))
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_*e)]
    exact (abs_sub_le _ (v k) _).trans (add_le_add (step k (by omega)) c)

theorem grid (A : ℕ → Type) [∀ m, Fintype (A m)] (p : ∀ m, A m → ℝ)
    (s : ℕ → ℝ) (d : ℕ → ℕ) (F : ∀ m, List (A m) → ℝ)
    (hp : ∀ m i, 0 ≤ p m i) (hs : ∀ m, 0 ≤ s m) (f : ℝ → ℝ)
    (law : ∀ x, 0 ≤ x → ∃ K : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ v : ℕ → ℝ, v 0 = f x ∧ v m = pair (p m) (s m) x (d m) (F m) (F m) ∧
      ∀ j, j < m → |v (j+1) - v j| ≤ K / (m:ℝ)^2) :
    Shape f := by
  refine limitShape f (fun m x => pair (p m) (s m) x (d m) (F m) (F m))
    (fun m => shape (spectrum (p m) (s m) (hp m) (hs m) (d m) (F m))) ?_
  intro x hx
  obtain ⟨K,L⟩ := law x hx
  have t : Tendsto (fun m : ℕ => K / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ t
  filter_upwards [L, eventually_gt_atTop 0] with m hm mpos
  obtain ⟨v,a,b,c⟩ := hm
  simp only [Real.dist_eq, ← a, ← b]
  refine (telescope v m _ c).trans_eq ?_
  have : (0:ℝ) < m := by exact_mod_cast mpos
  field_simp

theorem productDrift {I : Type} [Fintype I] (q a b : I → ℝ) (u v : ℝ) :
    (∑ i, q i*(a i*b i-u*v)) - v*(∑ i, q i*(a i-u)) - u*(∑ i, q i*(b i-v)) =
      ∑ i, q i*(a i-u)*(b i-v) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem occupation (n k H B x I C : ℝ) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (pos : 0 < x) (balance : x/2 * I ≤ n+n^2*k*H)
    (joint : |C| ≤ (2*B)^2*k*n/2 * I) :
    |C| ≤ 4*B^2*k*n*(n+n^2*k*H)/x := by
  apply (le_div_iff₀ pos).mpr
  apply (mul_le_mul_of_nonneg_right joint pos.le).trans
  have p : 0 ≤ 4*B^2*k*n := by positivity
  linarith only [mul_le_mul_of_nonneg_left balance p]

theorem decay (f : ℝ → ℝ) (K : ℝ) (bound : ∀ x, 0 < x → |f x| ≤ K/x) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := K)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa [Real.dist_eq] using bound x hx

end BranchNoise
