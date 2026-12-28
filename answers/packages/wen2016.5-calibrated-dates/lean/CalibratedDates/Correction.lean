module

public import CalibratedDates.Geometric

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

variable {ρ : ℝ} {A : Type*} {μ : (A → ℝ) → ℝ} {S : A → A} {f : A → ℝ}

theorem observed_range (h : ErrorRate ρ) (hm : Valid μ) (S : A → A) :
    Valid (observed ρ S μ) := by
  exact fun _ hf => tilted_range h (fun _ => hm _ (fun _ => hf _))

theorem observed_positive (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (S : A → A) :
    0 < observed ρ S μ f ↔ ∃ k : ℕ, 0 < μ (f ∘ S^[k]) :=
  tilted_positive h (fun _ => hm _ (fun _ => hf _))

theorem renewal (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (S : A → A) :
    observed ρ S μ f = (1-ρ) * μ f + ρ * observed ρ S μ (f ∘ S) := by
  have he := tilted_tail h (a := fun k => μ (f ∘ S^[k]))
    (fun _ => hm _ (fun _ => hf _)) 1
  have hind (k : ℕ) : f ∘ S^[k + 1] = (f ∘ S) ∘ S^[k] := by
    ext x
    simp only [Function.comp_apply, Function.iterate_succ_apply']
  simpa only [observed, partialSum, sum_range_one, weight, pow_zero, mul_one,
    Function.iterate_zero, Function.comp_id, pow_one, hind] using he

theorem correction (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (S : A → A) :
    invert ρ (observed ρ S μ f) (observed ρ S μ (f ∘ S)) = μ f := by
  rw [invert, div_eq_iff (sub_pos.mpr h.2).ne', renewal h hm hf S]
  ring

theorem learn_rate (h : ErrorRate ρ) (hm : Valid μ) (hf : InRange f) (hz : μ f = 0)
    (hv : ∃ k : ℕ, 0 < μ (f ∘ S^[k])) :
    0 < observed ρ S μ (f ∘ S) ∧ observed ρ S μ f / observed ρ S μ (f ∘ S) = ρ := by
  have he := renewal h hm hf S
  rw [hz,mul_zero,zero_add] at he
  have hp := (observed_positive h hm hf S).mpr hv
  rw [he] at hp
  have hb := pos_of_mul_pos_right hp h.1.le
  exact ⟨hb, (div_eq_iff hb.ne').mpr he⟩

theorem identifiable {σ : ℝ} {ν : (A → ℝ) → ℝ}
    (hr : ErrorRate ρ) (hs : ErrorRate σ) (hm : Valid μ) (hn : Valid ν)
    (hf : InRange f) (hz : μ f = 0) (hz' : ν f = 0) (hv : ∃ k : ℕ, 0 < μ (f ∘ S^[k]))
    (he : ∀ g, InRange g → observed ρ S μ g = observed σ S ν g) :
    ρ = σ ∧ ∀ g, InRange g → μ g = ν g := by
  have hk := (observed_positive hs hn hf S).mp
    ((he f hf) ▸ (observed_positive hr hm hf S).mpr hv)
  have hρ := (learn_rate hr hm hf hz hv).2.symm
  rw [he f hf, he (f ∘ S) (fun _ => hf _), (learn_rate hs hn hf hz' hk).2] at hρ
  subst σ
  refine ⟨rfl, fun g hg => ?_⟩
  rw [← correction hr hm hg S, ← correction hs hn hg S, he g hg, he (g ∘ S) (fun _ => hg _)]

end CalibratedDates
