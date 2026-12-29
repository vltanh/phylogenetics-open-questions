module

public import ThreeBlob.TestDefs
public import ThreeBlob.Channels

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

open Network

theorem arm_agrees (a b : Distances) (i : Port) :
    observedArm (readTriple a) i = observedArm (readTriple b) i ↔
      twiceArm a i = twiceArm b i := by
  by_cases hi : i = 0 <;> by_cases hj : i = 1 <;>
    simp [observedArm, readTriple, tripodArms, twiceArm, hi, hj] <;> norm_cast

/-- `cor:program` The rational finite-list test agrees with rectangularity of the observed support. -/
theorem cartesian_iff (rows : List Distances) :
    cartesian rows = true ↔ Rectangular (readTriple '' {d | d ∈ rows}) := by
  rw [cartesian,decide_eq_true_eq]
  constructor
  · rintro h i j hi _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    obtain ⟨c,hc,h₁,h₂⟩ := h i j hi a ha b hb
    exact ⟨_,⟨c,hc,rfl⟩,(arm_agrees _ _ _).mpr h₁,(arm_agrees _ _ _).mpr h₂⟩
  intro h i j hi a ha b hb
  obtain ⟨_,⟨c,hc,rfl⟩,h₁,h₂⟩ := h i j hi _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact ⟨c,hc,(arm_agrees _ _ _).mp h₁,(arm_agrees _ _ _).mp h₂⟩

/-- `cor:program` On a full separated support the Boolean program decides whether the center is trivial. -/
theorem program_identifies {V E : Type*} [Fintype V] [Fintype E]
    (N : Network V E) {w : (V → Bool) → ℝ} {l : E → ℝ}
    (hp : ∀ s, 0 < w s) (hl : N.Separated l) (rows : List Distances)
    (he : readTriple '' {d | d ∈ rows} = N.support l w) :
    cartesian rows = true ↔ N.Star := by
  rw [cartesian_iff,he,N.detects hp hl]

end ThreeBlob
