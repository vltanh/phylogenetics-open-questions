module
public import LinkedNeutrality.Odds
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X I J : Type} [Fintype X]

theorem optimum (P : I → X → ℝ) (a : X → ℝ) (α : ℝ) (ha : 0 ≤ α)
    (nn : ∀ i x, 0 ≤ P i x) :
    ∃ f, valid P f α ∧ ∀ g, valid P g α → mean a g ≤ mean a f := by
  have cont (p : X → ℝ) : Continuous (mean p) := by
    unfold mean
    exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x)
  have box : IsCompact {f : X → ℝ | rule f} :=
    isCompact_pi_infinite (s := fun _ : X => Set.Icc (0 : ℝ) 1) fun _ => isCompact_Icc
  have cuts : IsClosed {f : X → ℝ | ∀ i, mean (P i) f ≤ α * total (P i)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (cont (P i)) continuous_const
  have compact : IsCompact {f | valid P f α} := box.inter_right cuts
  have zero : valid P (fun _ => 0) α := by
    refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_⟩
    simpa [mean] using mul_nonneg ha (show 0 ≤ total (P i) from sum_nonneg fun x _ => nn i x)
  obtain ⟨f, hf, win⟩ := compact.exists_isMaxOn ⟨_, zero⟩ (cont a).continuousOn
  exact ⟨f, hf, fun _ hg => win hg⟩

theorem corrected (P : I → X → ℝ) (G : J → X → ℝ) (B α : ℝ)
    (hb : 1 ≤ B) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (cover : ∀ i, ∃ j, factorBound (G j) (P i) B)
    (f : X → ℝ) (hf : valid G f (allowance B α)) : valid P f α := by
  obtain ⟨bound, eq⟩ := invert B α hb ha
  refine ⟨hf.1, fun i => ?_⟩
  obtain ⟨j, cmp⟩ := cover i
  have size := odds (G j) (P i) f B (allowance B α) hb hf.1
    ⟨bound.1, bound.2.trans ha.2⟩ cmp (hf.2 j)
  rwa [eq] at size

theorem power_guarantee (P : I → X → ℝ) (G : J → X → ℝ) (a : X → ℝ) (B α : ℝ)
    (hb : 1 ≤ B) (ha : α ∈ Set.Icc (0:ℝ) 1)
    (cover : ∀ i, ∃ j, factorBound (G j) (P i) B) (subset : ∀ j, ∃ i, G j = P i)
    (f : X → ℝ) (hf : valid G f (allowance B α))
    (opt : ∀ g, valid G g (allowance B α) → mean a g ≤ mean a f) :
    valid P f α ∧ ∀ g, valid P g α → mean a g / (α+B^2*(1-α)) ≤ mean a f := by
  refine ⟨corrected P G B α hb ha cover f hf, ?_⟩
  intro g hg
  let d := α + B^2*(1-α)
  have large : 1 ≤ d := by
    unfold d
    have h : 1 ≤ B^2 := one_le_pow₀ hb
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha.2)]
  have pos : 0 < d := zero_lt_one.trans_le large
  let scaled := fun x => g x / d
  have scale (p : X → ℝ) : mean p scaled = mean p g / d := by
    simp only [mean, scaled, ← mul_div_assoc, ← sum_div]
  have ok : valid G scaled (allowance B α) := by
    refine ⟨fun x => ⟨div_nonneg (hg.1 x).1 pos.le,
      (div_le_self (hg.1 x).1 large).trans (hg.1 x).2⟩, fun j => ?_⟩
    obtain ⟨i, eq⟩ := subset j
    rw [eq, scale, allowance, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg.2 i) pos.le
  exact (scale a).ge.trans (opt scaled ok)

end LinkedNeutrality
