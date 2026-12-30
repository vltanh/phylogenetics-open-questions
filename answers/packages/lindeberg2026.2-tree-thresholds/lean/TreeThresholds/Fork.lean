module

public import TreeThresholds.ObstructionDefs
public import TreeThresholds.TreeDescend

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

namespace Obstruction
open Fork

variable {e : ℕ} {r s : Label (X e)} {V : Type*} {G : Diagram (X e) V}

lemma pt_ne (e : ℕ) : p e ≠ t e := by
  intro h
  have : b e ∈ (t e).val := h ▸ (show b e ∈ (p e).val by simp [p])
  simp [a,b,c,t] at this

lemma qt_ne (e : ℕ) : q e ≠ t e := by
  intro h
  have : b e ∈ (t e).val := h ▸ (show b e ∈ (q e).val by simp [q])
  simp [a,b,c,t] at this

lemma raw_shape : Raw (overlap e) r s ↔ (r = p e ∨ r = q e) ∧ s = t e := by
  simp [Raw,overlap,or_and_right]

lemma no_back (hr : Raw (overlap e) r s) : ¬ Returning (overlap e) r s := by
  intro h
  obtain ⟨k,rfl⟩ := raw_shape.mp hr
  rcases h.cases_head with h'|⟨w,f,_⟩
  · exact k.elim (fun a => pt_ne e (a.symm.trans h'.symm))
      (fun a => qt_ne e (a.symm.trans h'.symm))
  exact (raw_shape.mp f).1.elim (pt_ne e).symm (qt_ne e).symm

lemma forbidden (ht : G.IsTree) (h : G.Realizes (overlap e)) : False := by
  obtain ⟨l,hl,k⟩ := h
  have hp : Raw (overlap e) (p e) (t e) := raw_shape.mpr ⟨.inl rfl,rfl⟩
  have hq : Raw (overlap e) (q e) (t e) := raw_shape.mpr ⟨.inr rfl,rfl⟩
  have lp := hl _ (supported_pair (i:=overlap e) (.inl hp)).1
  have lq := hl _ (supported_pair (i:=overlap e) (.inl hq)).1
  have lt := hl _ (supported_pair (i:=overlap e) (.inl hp)).2
  have ha := lp.1 (a e) (by simp [p])
  have hc := lq.1 (c e) (by simp [q])
  rcases common_end ht (lp.1 (b e) (by simp [p])) (lq.1 (b e) (by simp [q])) with f|f
  · apply no_back hp
    apply (k.1 _ _ hp).2.mp
    refine lt.2 _ ?_
    intro x hx
    simp only [t,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ha
    exact f.trans hc
  apply no_back hq
  apply (k.1 _ _ hq).2.mp
  refine lt.2 _ ?_
  intro x hx
  simp only [t,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact f.trans ha
  exact hc

end Obstruction

end TreeThresholdsDraft.Proof
