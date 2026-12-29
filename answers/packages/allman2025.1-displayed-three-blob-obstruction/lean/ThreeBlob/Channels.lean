module

public import ThreeBlob.Bounds
public import ThreeBlob.Covariance

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

open MeasureTheory Filter Topology

/-- `thm:sample` Identification and the finite and limiting guarantees hold on one generic set. -/
theorem inference [Fintype E] [Fintype V] (N : Network V E) (b : E → ℝ) :
    ∀ᵐ l : N.Free, ∀ w : (V → Bool) → ℝ, (∀ s, 0 < w s) → (∑ s, w s) = 1 →
    (Rectangular (N.support (N.metric b l) w) ↔ N.Star) ∧
    (∀ m, N.failure (N.metric b l) w m ≤ N.coupons (N.metric b l) w m) ∧
    Tendsto (N.failure (N.metric b l) w) atTop (𝓝 0) := by
  filter_upwards [N.generic_lengths b] with l hl w hp hw
  exact ⟨N.detects hp hl,coupon_bound hp hw hl,support_consistent hp hw hl⟩

/-- `thm:sample` A finite family of restrictions shares a generic set of tree lengths. -/
theorem simultaneous {B I : Type*} [Fintype B] [Finite I]
    {U A : I → Type*} [∀ i, Fintype (U i)] [∀ i, Fintype (A i)]
    (M : ∀ i, Network (U i) (A i)) (b : ∀ i, A i → ℝ)
    (u : ∀ i, {e // (M i).TreeArc e} ↪ B) :
    ∀ᵐ l : B → ℝ, ∀ i, ∀ w : (U i → Bool) → ℝ, (∀ s, 0 < w s) → (∑ s, w s) = 1 →
      (Rectangular ((M i).support ((M i).metric (b i) (l ∘ u i)) w) ↔ (M i).Star) ∧
      Tendsto ((M i).failure ((M i).metric (b i) (l ∘ u i)) w) atTop (𝓝 0) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(M i).generic_projection (b i) (u i)] with l hl w hp hw
  exact ⟨(M i).detects hp hl,support_consistent hp hw hl⟩

/-- `lem:poly` Actual incidence coefficients give the switching polynomial. -/
theorem network_polynomial [Fintype E] [Fintype V]
    (N : Network V E) (g : V → ℝ) (l : E → ℝ) (i j : Port) :
    MvPolynomial.eval (Sum.elim g l)
      (switchingCovariancePoly (N.indicator i) (N.indicator j)) =
        N.cov (switchingWeight g) l i j := by
  rw [switching_covariance_polynomial]
  have he (k : Port) : armLength (N.indicator k) l = fun s => N.Length l s k := by
    funext s
    simp [armLength,indicator,Length,ArmEdges,sum_filter]
  rw [he,he]
  rfl

/-- `lem:poly` A nontrivial central blob has a nonzero covariance polynomial. -/
theorem nonzero_polynomial [Fintype E] [Fintype V]
    (h : ¬N.Star) :
    ∃ i j, i ≠ j ∧ switchingCovariancePoly (N.indicator i) (N.indicator j) ≠ 0 := by
  obtain ⟨e,i,j,he,hm⟩ := move_of_not_star h
  let g := fun _ : V => (1 / 2 : ℝ)
  have hp := switching_positive (g := g) (fun _ => by norm_num [g])
  obtain ⟨l,hl⟩ := (covariance_detects hp he hm (fun _ => 0)).exists
  refine ⟨i,j,hm.1,?_⟩
  intro hz
  exact hl (by rw [← network_polynomial,hz,map_zero])

end Network

end ThreeBlob
