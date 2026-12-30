module

public import ThresholdCutoff.Inference

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


def pattern (i j k l : Fin 4) : Prop :=
  (i ≠ j → i ≠ k → j ≠ k → l = k) ∧
  (i ≠ j → i ≠ l → j ≠ l → k = l) ∧
  (k ≠ l → k ≠ i → l ≠ i → j = i) ∧
  (k ≠ l → k ≠ j → l ≠ j → i = j)

variable {f : X → Fin 4} {depth : ℚ}

theorem pattern_of_short (hb : Barrier D depth f) (hs : SymmDist D)
    (h : Display D a b c e) (hshort : ¬ Distinct (f a) (f b) (f c) (f e)) :
    pattern (f a) (f b) (f c) (f e) := by
  refine ⟨fun h₁ h₂ h₃ => (hb.cluster _ _ _ _ h h₁ h₂ h₃).resolve_right hshort,?_,?_,?_⟩
  · intro h₁ h₂ h₃
    have hm := display_flip hs (display_swap hs (display_flip hs h))
    exact (hb.cluster _ _ _ _ hm h₁ h₂ h₃).resolve_right (by unfold Distinct at *; grind)
  · intro h₁ h₂ h₃
    exact (hb.cluster _ _ _ _ (display_flip hs h) h₁ h₂ h₃).resolve_right
      (by unfold Distinct at *; grind)
  · intro h₁ h₂ h₃
    exact (hb.cluster _ _ _ _ (display_flip hs (display_swap hs h)) h₁ h₂ h₃).resolve_right
      (by unfold Distinct at *; grind)

theorem closure_short (hb : Barrier D depth f) (hs : SymmDist D)
    (hd : Sound D (Deduce Q)) (hshort : ∀ a b c e, Q a b c e → width D a b c e < depth)
    (he : Deduce Q a b c e) : ¬ Distinct (f a) (f b) (f c) (f e) := by
  have hp {a b c e} (h : Deduce Q a b c e) := pattern_of_short hb hs (hd _ _ _ _ h)
  induction he with
  | input hq => exact fun hn => (not_le.mpr (hshort _ _ _ _ hq)) (hb.lower _ _ _ _ hn)
  | swap _ ih | flip _ ih => unfold Distinct at *; grind
  | first h k _ ih ik | second h k _ ih ik | third h k _ ih ik | fan h k _ ih ik =>
    have hm := hp h ih
    have hn := hp k ik
    unfold Distinct
    unfold pattern at hm hn
    grind

/-- Closure cannot cross an unwitnessed internal edge. -/
theorem short_incomplete {X : Type} (D : Distance X) (Q : ThresholdCutoff.Rel X)
    (depth : ℚ) (f : X → Fin 4) (hb : Barrier D depth f)
    (hs : SymmDist D) (ht : TreeIneq D) (h : Sound D Q)
    (hshort : ∀ a b c e, Q a b c e → width D a b c e < depth) : ¬ Complete Q := by
  obtain ⟨a,ha⟩ := hb.onto 0
  obtain ⟨b,hb'⟩ := hb.onto 1
  obtain ⟨c,hc⟩ := hb.onto 2
  obtain ⟨e,he⟩ := hb.onto 3
  have hdis : Distinct (f a) (f b) (f c) (f e) := by rw [ha,hb',hc,he]; unfold Distinct; decide
  have hd : Distinct a b c e := by unfold Distinct at *; grind
  intro hcomp
  have hw {a b c e} := @closure_short X D Q a b c e f depth hb hs
    (closure_sound D Q hs ht h) hshort
  rcases hcomp _ _ _ _ hd with hm|hm|hm
  · exact hw hm hdis
  · exact hw hm (by unfold Distinct at *; grind)
  · exact hw hm (by unfold Distinct at *; grind)

end ThresholdCutoffProof
