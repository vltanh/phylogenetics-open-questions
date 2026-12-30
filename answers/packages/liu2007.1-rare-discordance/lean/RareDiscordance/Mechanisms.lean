module

public import RareDiscordance.MechanismDefs
public import RareDiscordance.Channels

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X J : Type*} [Fintype J]

/-- `prop:mechanism` The mechanism mixture has unit mass and nonnegative coordinates. -/
theorem mechanism_law [Fintype X] (p : X → ℝ) (H : J → X → ℝ)
    (hp : ProbabilityVector p) (hh : ∀ j, ProbabilityVector (H j))
    (B : ℝ) (hB : B ≤ 1) (w : J → ℝ) (hw : w ∈ rareWeights B) :
    ProbabilityVector (mechanismLaw p H w) := by
  have he : 0 ≤ 1 - ∑ j, w j := sub_nonneg.mpr (hw.2.trans hB)
  refine ⟨fun x => add_nonneg (mul_nonneg he (hp.1 x))
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw.1 j) ((hh j).1 x)), ?_⟩
  simp only [mechanismLaw, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun j => (hh j).2, mul_one, sub_add_cancel]

lemma rare_directions (B : ℝ) (hB : 0 < B) (d : J → ℝ) :
    ∃ r ∈ rareWeights B, ∃ s ∈ rareWeights B, ∃ t : ℝ, 0 < t ∧ ∀ j, r j - s j = t * d j := by
  let t := B / (1 + ∑ j, |d j|)
  have h₀ : 0 ≤ ∑ j, |d j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 < t := by unfold t; positivity
  have h (u : J → ℝ) (hu : ∀ j, u j ≤ |d j|) :
      (fun j => t * max (u j) 0) ∈ rareWeights B := by
    refine ⟨fun j => mul_nonneg ht.le (le_max_right _ _), ?_⟩
    simp only [← Finset.mul_sum]
    calc
      _ ≤ t * (1 + ∑ j, |d j|) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_left zero_le_one)) ht.le
        exact Finset.sum_le_sum fun j _ => max_le (hu j) (abs_nonneg _)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨_,h d (fun _ => le_abs_self _),_,h (-d) (fun _ => neg_le_abs _),t,ht,?_⟩
  intro j
  simp only [Pi.neg_apply, ← mul_sub]
  congr 1
  rcases le_total (d j) 0 with h' | h' <;> simp [h']

lemma mechanism_difference (p : X → ℝ) (H : J → X → ℝ) (r s : J → ℝ) (x : X) :
    mechanismLaw p H r x - mechanismLaw p H s x = effect p H (r - s) x := by
  simp only [effect, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, mechanismLaw]
  ring

/-- `prop:mechanism` Fixed mechanism weights are identifiable exactly under the contrast rank condition. -/
theorem mechanism_identifiability (p : X → ℝ) (H : J → X → ℝ) (B : ℝ) (hB : 0 < B) :
    Set.InjOn (mechanismLaw p H) (rareWeights B) ↔
      ∀ d, effect p H d = 0 → d = 0 := by
  constructor
  · intro hi d hd
    obtain ⟨r,hr,s,hs,t,ht,he⟩ := rare_directions B hB d
    have h : mechanismLaw p H r = mechanismLaw p H s := by
      funext x
      apply sub_eq_zero.mp
      rw [mechanism_difference]
      simp only [effect, Pi.sub_apply, he, mul_assoc, ← Finset.mul_sum]
      change t * effect p H d x = 0
      rw [hd, Pi.zero_apply, mul_zero]
    have heq := hi hr hs h
    funext j
    apply (mul_eq_zero.mp _).resolve_left ht.ne'
    rw [← he, heq, sub_self]
  · intro hd r _ s _ he
    apply sub_eq_zero.mp
    apply hd
    funext x
    rw [← mechanism_difference, he, sub_self]
    rfl

end RareDiscordance
