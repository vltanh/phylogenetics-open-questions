module

public import FixedTierMixing.ChargedDisplay
public import FixedTierMixing.WarmMixing

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

lemma charged_comparison {V : Type*} [Fintype V] [eqV : DecidableEq V]
    {m : ℕ} {A : Fin m → Type*} [∀ i, Fintype (A i)]
    (N : V → Finset V) (R L : ℕ) (P : Kernel V) (μ : V → ℝ) (p : Reversible P μ) (b H : ℝ)
    (hb : 0 < b) (hh : 0 ≤ H) (low : EdgeFloor P μ N b)
    (J : Codes A → V) (k : ℕ) (emb : ChargedPaths N J k)
    (layers : Layers N R L univ (univ.image J)) :
    ∀ f, ∃ c : ℝ, H * (∑ x, (f x - c)^2) ≤
      (H * (4 + 2 * (R : ℝ))^L * (1 + 6 * k) / b) * energy P μ f := by
  intro f
  obtain ⟨c,hc⟩ := charged_display N P μ p b hb low J k emb f
  rw [Subsingleton.elim (fun x y : V => Classical.propDecidable (x = y)) eqV] at hc
  have h := layers_cost N P μ p b hb low f c _ _ R L layers
  let F := (4 + 2 * (R : ℝ))^L
  have hF : 0 ≤ F := by unfold F; positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hF)
  rw [← mul_sum] at h'
  refine ⟨c,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  nlinarith only [mul_le_mul_of_nonneg_left h' hh,
    mul_nonneg hh (energy_nonneg p f)]

/-- `thm:rotation` -/
theorem rotation_bound {V I : Type*} [Fintype V] [eqV : DecidableEq V]
    (n r : ℕ) (hn : 2 ≤ n) {A : Fin (n+2*r) → Type*} [∀ i, Fintype (A i)]
    (a : Actions V I) (μ : V → ℝ) (p lo ratio : ℝ)
    (hp : 0 < p) (hl : 0 < lo) (hg : 0 < ratio)
    (sample : Samples a (choices n r) (p / (maxArcs n r : ℝ)^2) (p/3))
    (law : boundedLaw μ lo (ratio*lo)) (J : Codes A → V)
    (display : ChargedPaths (neighbors a) J (2 * (n+2*r) * 2^r))
    (plan : Staging (neighbors a) n r (4*r+2) univ (univ.image J)) :
    let P := metropolis (proposal a) μ
    let R := rotationFactor n r ratio p
    Reversible P μ ∧ Comparison P μ R ∧
    (∀ ε : ℝ, 0 < ε → ∀ t : ℕ, 3*R/p * Real.log (1 / (4 * lo * ε^2)) ≤ t →
      ∀ x, tv P μ t x ≤ ε) ∧
    ∀ ε : ℝ, 0 < ε → ∀ s t : ℕ, 6*R/p ≤ s →
      3*R/p * Real.log (1 / (4 * (ratio*lo) * ε^2)) ≤ t →
      ∀ x, tv P μ (s+t) x ≤ ε := by
  intro P R
  have m : 0 < maxArcs n r := by unfold maxArcs; omega
  have hm : 0 < (maxArcs n r : ℝ) := by exact_mod_cast m
  let δ := p / (maxArcs n r : ℝ)^2
  have hd : 0 < δ := by unfold δ; positivity
  have pos (x) := hl.trans_le (law.2 x).1
  obtain ⟨q,g,supp,hold⟩ := proposal_law a (choices n r) δ (p/3) hd sample
  obtain ⟨rev,stay,_⟩ := metropolis_law _ q μ pos
  have low : EdgeFloor P μ (neighbors a) (lo * δ) := by
    intro x y hy
    have ne : x ≠ y := by
      rintro rfl
      exact supp.distinct x hy
    exact flow_floor _ μ pos lo δ (fun u => (law.2 u).1) hd.le x y ne
      (supp.proposal x y hy) (supp.proposal y x (g.symm _ _ hy))
  have unweighted : ∀ f, ∃ c : ℝ, (ratio*lo) * (∑ x, (f x - c)^2) ≤
      R * energy P μ f := by
    have layers := staged_layers _ n r _ _ _ plan
    have e : R = 1 + (ratio * lo) * (4 + 2 * (incidenceCap r : ℝ))^(4*r+2) *
        (1 + 6 * ((2 * (n+2*r) * 2^r : ℕ) : ℝ)) / (lo*δ) := by
      unfold R rotationFactor δ
      push_cast
      field_simp
      ring
    rw [e]
    intro f
    obtain ⟨c,hc⟩ := charged_comparison _ _ _ P μ rev _ (ratio*lo) (mul_pos hl hd)
      (by positivity) low J _ display layers f
    exact ⟨c,hc.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (energy_nonneg rev f))⟩
  have cmp : Comparison P μ R := by
    intro f
    obtain ⟨c,hc⟩ := unweighted f
    refine ⟨c, le_trans ?_ hc⟩
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (law.2 y).2 (sq_nonneg _)
  have hr : 0 < R := by unfold R rotationFactor; positivity
  refine ⟨rev,cmp,?_,?_⟩
  case refine_2 =>
    intro ε he s t hs ht x
    apply warm_mixing P μ rev law.1 R (ratio*lo) (p/3) hr (by positivity) (by positivity)
      (fun y => (law.2 y).2) (fun y => (hold y).trans (stay y)) unweighted s t _ x ε he
    · rwa [show R / (p/3) = 3*R/p by ring]
    · rwa [show 2*R / (p/3) = 6*R/p by ring]
  intro ε he t ht x
  apply tv_mixing P μ rev law.1 R (p/3) ε cmp hr (by positivity) he
    (fun y => (hold y).trans (stay y)) t x
  rw [show R / (p/3) = 3*R/p by ring]
  refine le_trans ?_ ht
  have hx := pos x
  have den : 4 * lo * ε^2 ≤ 4 * μ x * ε^2 := by
    gcongr
    exact (law.2 x).1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (one_div_le_one_div_of_le (by positivity) den)) (by positivity)

end FixedTierMixing.Proof
