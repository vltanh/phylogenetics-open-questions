module

public import CircularValidation.Conflict
public import CircularValidation.Framework

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}


lemma order_sound (h : within ε o d) (k : circular d) : ¬rejectsOrder ε o := by
  rintro ⟨p,j,r⟩
  have a := (Proof.circular_coordinates _ k.dis).2.2.mp k p j
  linarith [abs_le.mp (h.coeff p)]

lemma tree_sound (h : within ε o d) (k : treeCondition d) : ¬rejectsTree ε o := by
  rintro (⟨t,e,g⟩|⟨i,j,a,g⟩)
  · have y := abs_le.mp (Proof.quartet_gap_error d o ε h t)
    rw [k.1 t e] at y
    linarith
  · linarith [k.2 i j a,abs_le.mp (h i j),abs_le.mp (h i a),abs_le.mp (h a j)]

/-- `thm:joint` The common distance event covers every order, trial graph, split and test. -/
theorem Proof.joint_coverage {n : ℕ} (d o : Distance n) (ε : ℝ) (y : isDissimilarity d) (b : isDissimilarity o)
    (h : within ε o d) : covered ε d o := by
  refine ⟨Proof.selected_order_joint_soundness d o ε h,?_,?_,?_,?_,tree_sound h,?_⟩
  · exact fun B g => (Proof.isolation_error d o ε h B g (Equiv.refl _)).2
  · intro σ f g z j k r p u
    exact Proof.trial_interval _ _ _ _ _ _ (h.reindex σ) (y.reindex σ) (b.reindex σ) j k r p u
  · exact fun σ g z => Proof.residual_test _ _ g z ε (h.reindex σ)
  · intro B C t u v m r
    obtain ⟨f,q⟩ := Proof.isolation_conflict _ b B C t u v
    have p : 2*ε < min (isolation o B) (isolation o C) := lt_min m r
    exact ⟨f,by linarith,by linarith [abs_le.mp (Proof.quartet_gap_error _ _ _ h t)]⟩
  · rintro ⟨σ,g⟩ a
    exact order_sound (h.reindex σ) g (a σ)

/-- `thm:family` Familywise error control holds for the complete data-selected report. -/
theorem Proof.joint_level {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (d : Distance n) (o : Ω → Distance n)
    (y : isDissimilarity d) (e : ∀ x, isDissimilarity (o x)) (ε : ℝ) (α : ENNReal)
    (h : μ {x | ¬within ε (o x) d} ≤ α) :
    μ {x | ¬covered ε d (o x)} ≤ α := by
  apply le_trans _ h
  apply MeasureTheory.measure_mono
  exact fun x a k => a (Proof.joint_coverage _ _ _ y (e x) k)

end
end CircularValidation
