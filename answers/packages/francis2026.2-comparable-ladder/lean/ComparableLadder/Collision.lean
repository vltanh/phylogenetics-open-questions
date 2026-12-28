module

public import ComparableLadder.Trace

@[expose] public section

namespace ComparableLadder

variable {a b c : ℕ}

private def Up (u v : Trace) : Prop :=
  (u.x = true → v.x = true) ∧ (u.y = true → v.y = true) ∧
  (u.z = true → v.z = true) ∧ (u.d = true → v.d = true)

private theorem up_pair (p q : Trace) : Up q (pairT p q) := by
  simp only [Up,pairT,Bool.or_eq_true]
  tauto

private theorem up_paint (ts : List Tree) (q : Trace) :
    Up q (paint a b c ts q) := by
  induction ts with
  | nil => exact ⟨id,id,id,id⟩
  | cons t ts ih =>
    obtain ⟨w,x,y,z⟩ := up_pair (traceT a b c t) (paint a b c ts q)
    exact ⟨w ∘ ih.1,x ∘ ih.2.1,y ∘ ih.2.2.1,z ∘ ih.2.2.2⟩

private theorem up_congr (p : Trace) {u v : Trace} (h : Up u v) :
    Up (pairT p u) (pairT p v) := by
  simp only [Up,pairT,Bool.or_eq_true,Bool.and_eq_true] at *
  grind

private theorem paint_congr (ts : List Tree) {u v : Trace} (h : Up u v) :
    Up (paint a b c ts u) (paint a b c ts v) := by
  induction ts with
  | nil => exact h
  | cons t ts ih => exact up_congr _ ih

private def test (a b c : ℕ) (S P Q : List Tree) (l r : Trace) :=
  (paint a b c S (pairT (paint a b c P l) (paint a b c Q r))).d

private theorem redundant (S P Q : List Tree) (A B C D : Trace)
    (h : test a b c S P Q A (pairT (pairT D C) B) = true) :
    test a b c S P Q A (pairT D (pairT B C)) = true ∨
      test a b c S P Q (pairT A B) (pairT D C) = true := by
  by_cases hx : Up (pairT (pairT D C) B) (pairT D (pairT B C))
  · exact Or.inl ((paint_congr S (up_congr _ (paint_congr Q hx))).2.2.2 h)
  right
  apply (up_paint S _).2.2.2
  have hl := up_paint (a := a) (b := b) (c := c) P (pairT A B)
  have hr := up_paint (a := a) (b := b) (c := c) Q (pairT D C)
  generalize paint a b c P (pairT A B) = L at *
  generalize paint a b c Q (pairT D C) = R at *
  simp only [Up,pairT,Bool.or_eq_true,Bool.and_eq_true] at hx hl hr ⊢
  grind

private theorem reflected (a b c : ℕ) (S P Q : List Tree) (A B C D : Trace) :
    (test a b c S P Q (pairT A (pairT B C)) D ||
     test a b c S P Q (pairT A B) (pairT D C) ||
     test a b c S P Q A (pairT D (pairT B C)) ||
     test a b c S P Q A (pairT (pairT D C) B)) =
    (test a b c S Q P (pairT D (pairT C B)) A ||
     test a b c S Q P (pairT D C) (pairT A B) ||
     test a b c S Q P D (pairT A (pairT C B)) ||
     test a b c S Q P D (pairT (pairT A B) C)) := by
  have h := redundant (a := a) (b := b) (c := c) S P Q A B C D
  have k := redundant (a := a) (b := b) (c := c) S Q P D C B A
  have e (u v : Trace) : test a b c S Q P u v = test a b c S P Q v u := by
    simp only [test,pair_comm (paint a b c Q u)]
  rw [Bool.eq_iff_iff]
  simp only [e,pair_comm C B,Bool.or_eq_true] at h k ⊢
  grind

set_option maxHeartbeats 800000 in
theorem matches_suffice {f g : Extension} (h : Matches f g) :
    R false f = R true g := by
  ext ⟨a,b,c⟩
  rw [mem_R,mem_R]
  have ee : found false a b c (applySlots a b c f) = found true a b c (applySlots a b c g) := by
    have he (s t : Slot) (hs : matchSlot s = some t) :
        paint a b c (g t) = paint a b c (f s) := by
      have hx := h s
      rw [hs] at hx
      exact (paint_iso hx).symm
    have hf (s : Slot) (hs : matchSlot s = none) : f s = [] ∧ g s = [] := by
      have hx := h s
      rw [hs] at hx
      exact hx
    have emp (v : Trace) : paint a b c [] v = v := rfl
    simp only [found,traceSwitch,applySlots,
      he .stem .stem rfl,he .rootP .rootQ rfl,he .rootQ .rootP rfl,
      he .pA .tD rfl,he .tD .pA rfl,he .sB .uC rfl,he .uC .sB rfl,
      (hf .pV rfl).1,(hf .pV rfl).2,(hf .qV rfl).1,(hf .qV rfl).2,
      (hf .qT rfl).1,(hf .qT rfl).2,(hf .vS rfl).1,(hf .vS rfl).2,
      (hf .tU rfl).1,(hf .tU rfl).2,(hf .sU rfl).1,(hf .sU rfl).2,
      emp,Bool.false_eq_true,ite_true,ite_false,nil_right]
    exact reflected a b c (f .stem) (f .rootP) (f .rootQ)
      (paint a b c (f .pA) (atomT a b c 0)) (paint a b c (f .sB) (atomT a b c 1))
      (paint a b c (f .uC) (atomT a b c 2)) (paint a b c (f .tD) (atomT a b c 3))
  rw [ee]

theorem core_collision : R false emptyExtension = R true emptyExtension := by
  apply matches_suffice
  intro s
  cases s <;> simp [matchSlot,emptyExtension]

end ComparableLadder
