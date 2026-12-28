module
public import WernQuartets.Classification
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Filter

/-- The exact-support and successful-selection events may share randomness.
Uniform choice on exact support specifies their joint mass. -/
theorem six_cycle_limit {Ω : Type} (μ : ℕ → Set Ω → ℝ)
    (mono : ∀ m, Monotone (μ m)) (compl : ∀ m E, μ m Eᶜ = 1 - μ m E)
    (partition : ∀ m E G, μ m G = μ m (E ∩ G) + μ m (Eᶜ ∩ G))
    (E G : ℕ → Set Ω)
    (exactInput : Tendsto (fun m => μ m (E m)) atTop (nhds 1))
    (uniform : ∀ m, μ m (E m ∩ G m) =
      μ m (E m) * (uniformSuccess (cycleSupport 6) (caterpillar geneticRank) : ℝ)) :
    (∀ m, |μ m (G m) - 1 / 9| ≤ 1 - μ m (E m)) ∧
    Tendsto (fun m => μ m (G m)) atTop (nhds (1 / 9)) := by
  have bound (m : ℕ) : |μ m (G m) - 1 / 9| ≤ 1 - μ m (E m) := by
    have lo := mono m (Set.inter_subset_right (s := E m) (t := G m))
    have hi := mono m (Set.inter_subset_left (s := (E m)ᶜ) (t := G m))
    rw [compl] at hi
    have u := uniform m
    rw [six_cycle_uniform] at u
    push_cast at u
    have p := partition m (E m) (G m)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨bound,?_⟩
  have lim := (tendsto_const_nhds (x := (1 : ℝ))).sub exactInput
  rw [sub_self] at lim
  have lower := (tendsto_const_nhds (x := (1/9 : ℝ))).sub lim
  have upper := (tendsto_const_nhds (x := (1/9 : ℝ))).add lim
  rw [sub_zero] at lower
  rw [add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper ?_ ?_
  · intro m
    dsimp only
    linarith [(abs_le.mp (bound m)).1]
  · intro m
    dsimp only
    linarith [(abs_le.mp (bound m)).2]

end WernQuartets
