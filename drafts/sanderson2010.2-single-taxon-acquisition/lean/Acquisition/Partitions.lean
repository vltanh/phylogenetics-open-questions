module
public import Acquisition.Defs

/-! # The partition universe for arbitrary single-entry acquisitions -/
@[expose] public section
namespace Acquisition
variable {X L : Type*}

theorem partition_universe (M : L → X → Prop) (x : L → X) (P : Set L) :
    FourWay (augment M x P) ↔
      ∀ q : X → Fin 4, Function.Surjective q → (¬ ∃ i, Hits q (M i)) →
        ∃ i ∈ P, Hits q (fun t => M i t ∨ t=x i) := by
  classical
  constructor
  · intro w q sq fail
    obtain ⟨i,hi⟩ := w q sq
    have active : i ∈ P := by
      by_contra hn
      exact fail ⟨i,by simpa [Hits,augment,hn] using hi⟩
    exact ⟨i,active,by simpa [Hits,augment,active] using hi⟩
  · intro h q sq
    by_cases old : ∃ i, Hits q (M i)
    · obtain ⟨i,hit⟩ := old
      refine ⟨i,fun j => ?_⟩
      obtain ⟨t,mt,e⟩ := hit j
      exact ⟨t,Or.inl mt,e⟩
    · obtain ⟨i,pi,hit⟩ := h q sq old
      exact ⟨i,by simpa [Hits,augment,pi] using hit⟩

end Acquisition
