module
public import WernQuartets.Forced
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Masked
open Filter

/-- A successful reconstruction requires cuts from a common deletion.
The child cut is tested on the side with mask 127 when that side occurs. -/
theorem failure_limit {Ω : Type} (μ : ℕ → Set Ω → ℝ)
    (nonneg : ∀ m E, 0 ≤ μ m E) (mono : ∀ m, Monotone (μ m))
    (compl : ∀ m E, μ m Eᶜ = 1 - μ m E)
    (Q : ℕ → Ω → Set (ℕ × ℕ)) (A B : ℕ → Ω → ℕ)
    (exactInput : Tendsto (fun m => μ m {w | Q m w = {q | q ∈ input}}) atTop (nhds 1))
    (terminal : ∀ m w, Q m w = {q | q ∈ input} →
      Stationary 11 input (A m w) ∧
      (A m w = 127 ∨ A m w = other 11 127 →
        ∃ d, Stationary 8 (childData d) (B m w)))
    (success : ℕ → Set Ω)
    (compatible : ∀ m w, w ∈ success m → ∃ (r : Fin 8) (e : ℕ), e ∈ edges r ∧
      (A m w = e ∨ A m w = other 11 e) ∧
      (e = 127 → ∃ f ∈ childEdges r, B m w = f ∨ B m w = other 8 f)) :
    Tendsto (fun m => μ m (success m)) atTop (nhds 0) := by
  have upper := (tendsto_const_nhds (x := (1 : ℝ))).sub exactInput
  rw [sub_self] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun m => nonneg m _) ?_
  intro m
  dsimp only
  rw [← compl]
  apply mono m
  intro w hw hq
  obtain ⟨r,e,he,hor,inside⟩ := compatible m w hw
  obtain ⟨s,t⟩ := terminal m w hq
  obtain ⟨eq,_,bad⟩ := unmarked_obstruction r e _ he hor s
  obtain ⟨f,hf,hb⟩ := inside eq
  subst e
  obtain ⟨d,hd⟩ := t hor
  exact bad d f _ hf hb hd

end WernQuartets.Masked
