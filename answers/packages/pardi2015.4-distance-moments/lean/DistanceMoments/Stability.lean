module

public import DistanceMoments.Grouping

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

open Filter Topology

lemma eventually_small {I : Type} {l : Filter I} {τ : I → ℝ} {x : ℝ}
    (h : Tendsto τ l (𝓝 0)) (b : 0 < x) : ∀ᶠ i in l, 2 * τ i < x := by
  filter_upwards [h.eventually_lt_const (show 0 < x / 2 by linarith)] with i t
  linarith

/-- `thm:stable` Eventual scan decisions and convergence of the recovered parameters. -/
theorem Proof.stability {X I : Type} (l : Filter I) (τ : I → ℝ)
    (m : ContrastMoments X) (r : I → ContrastMoments X) (h : Tendsto τ l (𝓝 0))
    (a : ∀ᶠ i in l, |m.v - (r i).v| ≤ τ i)
    (b : ∀ᶠ i in l, |determinant m - determinant (r i)| ≤ τ i)
    (v : Tendsto (fun i => (r i).v) l (𝓝 m.v))
    (t : Tendsto (fun i => (r i).t) l (𝓝 m.t))
    (g : ∀ xy, Tendsto (fun i => (r i).g xy) l (𝓝 (m.g xy))) :
    (∀ᶠ i in l, passes (τ i) (r i) ↔ m.accepted) ∧
    (0 < m.v → Tendsto (fun i => (r i).prob) l (𝓝 m.prob) ∧
      ∀ xy, Tendsto (fun i => (r i).vec xy) l (𝓝 (m.vec xy))) := by
  constructor
  · have k : ∀ᶠ i in l, 0 < m.v → 2 * τ i < m.v := by
      by_cases d : 0 < m.v
      · exact (eventually_small h d).mono (fun _ j _ => j)
      exact Eventually.of_forall (fun _ a => False.elim (d a))
    have w : ∀ᶠ i in l, determinant m ≠ 0 → 2 * τ i < |determinant m| := by
      by_cases d : determinant m ≠ 0
      · exact (eventually_small h (abs_pos.mpr d)).mono (fun _ j _ => j)
      exact Eventually.of_forall (fun _ a => False.elim (d a))
    filter_upwards [a,b,k,w] with i e f x y
    exact Proof.threshold _ _ _ e f x y
  intro w
  have j : 0 < m.gap := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) w))
  have k : Tendsto (fun i => (r i).gap) l (𝓝 m.gap) :=
    (((t.div v w.ne').pow 2).add ((tendsto_const_nhds (x := (4 : ℝ))).mul v)).sqrt
  refine ⟨?_,fun xy => (k.div v w.ne').mul (g xy)⟩
  exact (tendsto_const_nhds.sub (t.div (v.mul k) (mul_pos w j).ne')).div
    tendsto_const_nhds (by norm_num)

/-- `cor:stablegroup` Eventual grouping under covariance errors below threshold. -/
theorem Proof.stable_group {X H I : Type} [Fintype H] (Z : Switch H → Metric X)
    (u : H → Metric X) (p : H → ℝ) (hp : Interior p) (a : Affine Z u)
    (Q T : Quartet X) (i j : H) (s : Isolates Q u i) (t : Isolates T u j)
    (l : Filter I) (τ : I → ℝ) (r : I → ContrastMoments X) (h : Tendsto τ l (𝓝 0))
    (b : ∀ᶠ x in l, |Q.eval (moments p Z T).g - Q.eval (r x).g| ≤ τ x) :
    ∀ᶠ x in l, linked (τ x) Q (r x) ↔ i = j := by
  by_cases c : Q.eval (moments p Z T).g ≠ 0
  · filter_upwards [b,eventually_small h (abs_pos.mpr c)] with x d e
    exact Proof.grouping _ _ _ hp a Q T i j s t _ _ d (fun _ => e)
  exact b.mono (fun _ d => Proof.grouping _ _ _ hp a Q T i j s t _ _ d
    (fun z => False.elim (c z)))

end
end DistanceMoments
