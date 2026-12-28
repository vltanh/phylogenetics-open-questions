module

public import FixedTierMixing.Display
public import FixedTierMixing.Metropolis
public import FixedTierMixing.Mixing

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `thm:layer` -/
theorem layer_mixing {V : Type*} [Fintype V] [eqV : DecidableEq V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (d C L : ℕ) (g : MoveGraph N d)
    (Q : Kernel V) (q : Markov Q) (μ : V → ℝ)
    (δ h lo hi : ℝ) (hd : 0 < δ) (hh : 0 < h) (hl : 0 < lo) (hu : 0 < hi)
    (support : Supported N Q δ) (hold : ∀ x, h ≤ Q x x) (law : boundedLaw μ lo hi)
    (J : Codes A → V) (M : ℕ) (emb : Display3 N M J)
    (layers : Layers N C L univ (univ.image J)) :
    let R := 1 + layerFactor d C L m M hi (lo * δ)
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
    rw [Subsingleton.elim eqV (fun x y => Classical.propDecidable (x = y))] at layers
    obtain ⟨c,hc⟩ := layer_comparison N d C L g _ μ p _ hi (mul_pos hl hd) hu.le low
      (fun x => (law.2 x).2) J M emb layers f
    exact ⟨c,hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (energy_nonneg p f))⟩
  have hr : 0 < R := by unfold R layerFactor; positivity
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
