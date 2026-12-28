module

public import ThresholdCutoff.Model

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof


variable {X : Type} {D d : Distance X} {Q R : ThresholdCutoff.Rel X} {a b c e : X}


theorem display_swap (hs : SymmDist D) (h : Display D a b c e) : Display D b a c e := by
  simp only [Display,lt_min_iff,Distinct] at *
  rw [hs b a]
  refine ⟨by grind, ?_, ?_⟩ <;> linarith

theorem display_flip (hs : SymmDist D) (h : Display D a b c e) : Display D c e a b := by
  simp only [Display,lt_min_iff,Distinct] at *
  rw [hs c a,hs c b,hs e b,hs e a]
  refine ⟨by grind, ?_, ?_⟩ <;> linarith

def joinDepth (D : Distance X) (a b c : X) := D a b + D a c - D b c

theorem min_join (hs : SymmDist D) (ht : TreeIneq D) (a b c e : X) :
    min (joinDepth D a b c) (joinDepth D a c e) ≤ joinDepth D a b e := by
  have h := ht b e a c
  rw [hs b a,hs e c,hs e a] at h
  unfold joinDepth
  rw [min_le_iff]
  rcases le_max_iff.mp h with h|h
  · right; linarith
  · left; linarith

theorem low_join (hs : SymmDist D) (ht : TreeIneq D) (a b c e : X)
    (h : joinDepth D a b c < joinDepth D a c e) :
    joinDepth D a b e = joinDepth D a b c := by
  have hl := min_join hs ht a b c e
  rw [min_eq_left h.le] at hl
  have hu := min_join hs ht a b e c
  have he : joinDepth D a e c = joinDepth D a c e := by unfold joinDepth; rw [hs e c]; ring
  rw [he] at hu
  exact le_antisymm ((min_le_iff.mp hu).resolve_right (not_le.mpr h)) hl

theorem at_root :
    Display D a b c e ↔ Distinct a b c e ∧
      joinDepth D a b c < joinDepth D a c e ∧ joinDepth D a b e < joinDepth D a c e := by
  simp only [Display,lt_min_iff,joinDepth]
  constructor <;> rintro ⟨ha,hb,hc⟩ <;> exact ⟨ha,by linarith,by linarith⟩

theorem infer_chain (hs : SymmDist D) (ht : TreeIneq D) {z : X}
    (h : Display D a b c z) (k : Display D a c z e) (hne : b ≠ e) :
    Display D a b c e ∧ Display D a b z e ∧ Display D b c z e := by
  rw [at_root] at h k
  have h₁ := low_join hs ht _ _ _ _ h.2.1
  have h₂ := low_join hs ht _ _ _ _ k.2.1
  have h₃ := low_join hs ht a b c e (by linarith [h.2.1])
  refine ⟨at_root.mpr ⟨?_,?_,?_⟩,at_root.mpr ⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals try unfold Distinct at *; grind
  unfold joinDepth at *
  rw [lt_min_iff]
  constructor <;> linarith

theorem infer_fan (hs : SymmDist D) (ht : TreeIneq D) {z : X}
    (h : Display D a b c z) (k : Display D a b c e) (hne : z ≠ e) :
    Display D a b z e := by
  rw [at_root] at h k ⊢
  have h₁ := low_join hs ht _ _ _ _ h.2.1
  have h₂ := low_join hs ht _ _ _ _ k.2.1
  have hl := min_join hs ht a z c e
  have he : joinDepth D a z c = joinDepth D a c z := by unfold joinDepth; rw [hs z c]; ring
  rw [he] at hl
  have hu := lt_of_lt_of_le (lt_min_iff.mpr ⟨h.2.1,k.2.1⟩) hl
  exact ⟨by unfold Distinct at *; grind,by linarith,by linarith⟩

/-- Every split obtained by dyadic closure is displayed by each supporting metric. -/
theorem closure_sound {X : Type} (D : Distance X) (Q : ThresholdCutoff.Rel X)
    (hs : SymmDist D) (ht : TreeIneq D) (h : Sound D Q) :
    Sound D (Deduce Q) := by
  intro a b c e he
  induction he with
  | input hq => exact h _ _ _ _ hq
  | swap _ ih => exact display_swap hs ih
  | flip _ ih => exact display_flip hs ih
  | first _ _ hn ih ik => exact (infer_chain hs ht ih ik hn).1
  | second _ _ hn ih ik => exact (infer_chain hs ht ih ik hn).2.1
  | third _ _ hn ih ik => exact (infer_chain hs ht ih ik hn).2.2
  | fan _ _ hn ih ik => exact infer_fan hs ht ih ik hn

theorem closure_mono (h : ∀ a b c e, Q a b c e → R a b c e)
    (he : Deduce Q a b c e) : Deduce R a b c e := by
  induction he with
  | input hq => exact .input (h _ _ _ _ hq)
  | swap _ ih => exact .swap ih
  | flip _ ih => exact .flip ih
  | first _ _ hn ih ik => exact .first ih ik hn
  | second _ _ hn ih ik => exact .second ih ik hn
  | third _ _ hn ih ik => exact .third ih ik hn
  | fan _ _ hn ih ik => exact .fan ih ik hn

theorem complete_mono (h : ∀ a b c e, Q a b c e → R a b c e)
    (hc : Complete Q) : Complete R := by
  intro a b c e he
  exact (hc a b c e he).imp (closure_mono h) (Or.imp (closure_mono h) (closure_mono h))

theorem no_conflict (h : Sound D (Deduce Q)) : ¬ Conflict Q := by
  rintro ⟨a,b,c,e,ha,hb⟩
  exact lt_asymm (lt_min_iff.mp (h _ _ _ _ ha).2).1 (lt_min_iff.mp (h _ _ _ _ hb).2).1

theorem display_derived (hs : SymmDist D) (h : Sound D (Deduce Q)) (ha : Display D a b c e)
    (he : Resolves (Deduce Q) a b c e) : Deduce Q a b c e := by
  rcases he with he|he|he
  · exact he
  · exact False.elim (lt_asymm (lt_min_iff.mp ha.2).1 (lt_min_iff.mp (h _ _ _ _ he).2).1)
  · have hb := (lt_min_iff.mp (h _ _ _ _ he).2).1
    rw [hs e c] at hb
    exact False.elim (lt_asymm (lt_min_iff.mp ha.2).2 hb)

theorem closure_exact (hs : SymmDist D) (h : Sound D (Deduce Q)) (hc : Complete Q) : Deduce Q = Display D := by
  funext a b c e
  exact propext ⟨h a b c e,fun ha => display_derived hs h ha (hc a b c e ha.1)⟩

end ThresholdCutoffProof
