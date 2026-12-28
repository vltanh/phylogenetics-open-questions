module

public import FixedTierMixing.Portal
public import FixedTierMixing.Metropolis
public import FixedTierMixing.Mixing

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `thm:product` -/
theorem product_comparison {V : Type*} [Fintype V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d L : ℕ) (g : MoveGraph N d)
    (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (b H : ℝ)
    (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b) (high : ∀ x, μ x ≤ H)
    (J : Codes A → V) (emb : Embedding3 N J) (routes : Routes N J L) :
    Comparison P μ (productFactor d L m H b) := by
  choose a route using routes
  intro f
  obtain ⟨c,hc⟩ := embedded_variance N d g P μ p b hb low J emb f
  have step := route_sum g p hb low route f
  have mid := bound_fibers a (ballBound d L) (fibers g route)
    (fun u => (f (J u) - c)^2) (fun _ => sq_nonneg _)
  refine ⟨c,(split_variance high (J ∘ a) f c hh).trans ?_⟩
  simp only [productFactor,Function.comp_apply]
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  nlinarith only [mul_le_mul_of_nonneg_left step hh,
    mul_le_mul_of_nonneg_left mid (mul_nonneg hh hb.le),
    mul_le_mul_of_nonneg_left hc (mul_nonneg hh (Nat.cast_nonneg (ballBound d L)))]

/-- `thm:product` -/
theorem product_mixing {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d L : ℕ) (g : MoveGraph N d)
    (Q : Kernel V) (q : Markov Q) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (support : Supported N Q δ) (hold : ∀ x, h ≤ Q x x) (law : boundedLaw μ lo hi)
    (J : Codes A → V) (emb : Embedding3 N J) (routes : Routes N J L) :
    let R := 1 + productFactor d L m hi (lo * δ)
    Reversible (metropolis Q μ) μ ∧ Comparison (metropolis Q μ) μ R ∧
    ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, R / h * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv (metropolis Q μ) μ t x ≤ ε := by
  intro R
  have pos (x) := hl.trans_le (law.2 x).1
  obtain ⟨p,stay,_⟩ := metropolis_law Q q μ pos
  have low : EdgeFloor (metropolis Q μ) μ N (lo * δ) := by
    intro x y hy
    have ne : x ≠ y := by
      rintro rfl
      exact support.distinct x hy
    exact flow_floor Q μ pos lo δ (fun u => (law.2 u).1) hd.le x y ne
      (support.proposal x y hy) (support.proposal y x (g.symm _ _ hy))
  have cmp : Comparison (metropolis Q μ) μ R := by
    intro f
    obtain ⟨c,hc⟩ := product_comparison N d L g _ μ p _ hi (mul_pos hl hd) hu.le low
      (fun x => (law.2 x).2) J emb routes f
    exact ⟨c,hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (energy_nonneg p f))⟩
  have hr : 0 < R := by unfold R productFactor; positivity
  refine ⟨p,cmp,?_⟩
  intro ε he t ht x
  apply tv_mixing _ μ p law.1 R h ε cmp hr hh he (fun y => (hold y).trans (stay y)) t x
  have hx := pos x
  refine le_trans ?_ ht
  have den : 4 * lo * ε^2 ≤ 4 * μ x * ε^2 := by
    gcongr
    exact (law.2 x).1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le (by positivity) den)) (by positivity)

end FixedTierMixing.Proof
