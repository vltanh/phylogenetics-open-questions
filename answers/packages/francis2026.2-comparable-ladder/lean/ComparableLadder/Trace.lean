module

public import ComparableLadder.TraceDefs

@[expose] public section

namespace ComparableLadder

variable {a b c e : ℕ}

@[simp] theorem nil_left (t : Trace) : pairT nilT t = t := by
  simp [pairT,nilT]

@[simp] theorem nil_right (t : Trace) : pairT t nilT = t := by
  simp [pairT,nilT]

theorem pair_comm (l r : Trace) : pairT l r = pairT r l := by
  simp [pairT,Bool.or_left_comm,Bool.or_comm]

@[simp] theorem trace_x (t : Tree) : (traceT a b c t).x = true ↔ a ∈ t.leaves := by
  induction t <;> simp_all [Tree.leaves,traceT,atomT,pairT]
  exact eq_comm

@[simp] theorem trace_y (t : Tree) : (traceT a b c t).y = true ↔ b ∈ t.leaves := by
  induction t <;> simp_all [Tree.leaves,traceT,atomT,pairT]
  exact eq_comm

@[simp] theorem trace_z (t : Tree) : (traceT a b c t).z = true ↔ c ∈ t.leaves := by
  induction t <;> simp_all [Tree.leaves,traceT,atomT,pairT]
  exact eq_comm

@[simp] theorem trace_d (t : Tree) : (traceT a b c t).d = true ↔ t.displays a b c := by
  induction t <;> simp_all [Tree.displays,traceT,atomT,pairT,or_assoc,and_assoc]

theorem trace_iso {t u : Tree} (h : Tree.Iso t u) :
    traceT a b c t = traceT a b c u := by
  induction h <;> simp_all [traceT]
  exact pair_comm _ _

theorem paint_iso {ts us : List Tree} (h : List.Forall₂ Tree.Iso ts us) :
    paint a b c ts = paint a b c us := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    funext v
    simp only [paint,List.foldr_cons,trace_iso (a := a) (b := b) (c := c) h]
    exact congrArg _ (congrFun ih v)

def optT (a b c : ℕ) : Option Tree → Trace
  | none => nilT
  | some t => traceT a b c t

@[simp] theorem opt_join (l r : Option Tree) :
    optT a b c (join l r) = pairT (optT a b c l) (optT a b c r) := by
  cases l <;> cases r <;> simp [join,optT,traceT]

@[simp] theorem opt_deco (f : Extension) (s : Slot) (r : Option Tree) :
    optT a b c (decorate f s r) = applySlots a b c f s (optT a b c r) := by
  unfold decorate applySlots paint
  induction f s with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons,List.foldr_cons,opt_join,ih]; rfl

theorem trace_switch (m p q : Bool) (f : Extension) :
    optT a b c (switchTree m f p q) = traceSwitch m a b c (applySlots a b c f) p q := by
  cases p <;> cases q <;> simp only [switchTree,traceSwitch, opt_deco, opt_join, Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem trace_eq (m : Bool) (f : Extension) :
    found m a b c (applySlots a b c f) = true ↔
      ∃ p q : Bool, ∃ t, switchTree m f p q = some t ∧ t.displays a b c := by
  have h (p q : Bool) : (traceSwitch m a b c (applySlots a b c f) p q).d = true ↔
      ∃ t, switchTree m f p q = some t ∧ t.displays a b c := by
    rw [← trace_switch]
    cases switchTree m f p q <;> simp [optT,nilT]
  simp only [found,Bool.or_eq_true,h,Bool.exists_bool]
  simp only [or_assoc,or_comm]

theorem mem_R (m : Bool) (f : Extension) :
    (a,b,c) ∈ R m f ↔ a < b ∧ c ≠ a ∧ c ≠ b ∧
      found m a b c (applySlots a b c f) = true := by
  rw [trace_eq]
  rfl

theorem eq_found {m n : Bool} {f g : Extension} (h : R m f = R n g)
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) :
    found m a b c (applySlots a b c f) = found n a b c (applySlots a b c g) := by
  rw [Bool.eq_iff_iff,trace_eq,trace_eq]
  have hy := Set.ext_iff.mp h (a,b,c)
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _) at hy
  exact ⟨fun u => (hy.mp ⟨hab,hca,hcb,u⟩).2.2.2,
    fun u => (hy.mpr ⟨hab,hca,hcb,u⟩).2.2.2⟩

end ComparableLadder
