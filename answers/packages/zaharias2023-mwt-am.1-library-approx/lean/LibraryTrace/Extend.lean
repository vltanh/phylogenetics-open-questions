module
public import LibraryTrace.Definitions
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LibraryTrace
open Finset Filter
open scoped Classical

theorem spaced_extension {k : ℕ} {width : Layout k}
    (slot : (i : Fin k) → Fin (width i) → Option ℕ)
    (inc : ∀ i x y p q, x < y → slot i x = some p → slot i y = some q → p < q) :
    ∃ (trace : Trace width) (scale : ℕ), 0 < scale ∧
      ∀ i x p, slot i x = some p → trace.column i x = scale * (p+1) := by
  let scale := univ.sup width + 1
  let offset (i : Fin k) (x : Fin (width i)) :=
    match slot i x with
    | none => 0
    | some p => scale * (p+1) - x.val
  let col (i : Fin k) (x : Fin (width i)) := x.val + (Iic x).sup (offset i)
  have mono (i : Fin k) : StrictMono (col i) := by
    intro x y h
    refine Nat.add_lt_add_of_lt_of_le (Fin.lt_def.mp h) (Finset.sup_mono ?_)
    intro z hz
    exact mem_Iic.mpr ((mem_Iic.mp hz).trans h.le)
  have hit (i : Fin k) (x : Fin (width i)) (p : ℕ) (hx : slot i x = some p) :
      col i x = scale * (p+1) := by
    have bound : x.val < scale :=
      x.isLt.trans_le ((Finset.le_sup (f := width) (mem_univ i)).trans (Nat.le_succ _))
    have eq : (Iic x).sup (offset i) = offset i x := by
      refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (mem_Iic.mpr le_rfl))
      intro y hy
      rcases (mem_Iic.mp hy).eq_or_lt with rfl | lt
      · exact le_rfl
      cases h : slot i y with
      | none => simp [offset,h]
      | some q =>
        have l := Nat.mul_le_mul_left scale (show q+1 ≤ p from inc i y x q p lt h hx)
        simp only [offset,h,hx]
        rw [Nat.mul_succ scale p]
        apply (Nat.sub_le _ _).trans
        exact Nat.le_sub_of_add_le (Nat.add_le_add l bound.le)
    unfold col
    rw [eq]
    simp only [offset,hx]
    rw [Nat.mul_succ]
    exact Nat.add_sub_of_le (bound.le.trans (Nat.le_add_left scale _))
  exact ⟨⟨col,mono⟩,scale,Nat.succ_pos _,hit⟩

lemma extend_slots {k : ℕ} {width : Layout k}
    (slot : (i : Fin k) → Fin (width i) → Option ℕ)
    (inc : ∀ i x y p q, x < y → slot i x = some p → slot i y = some q → p < q) :
    ∃ trace : Trace width, ∀ i j x y, coincides (slot i x) (slot j y) →
      trace.column i x = trace.column j y := by
  obtain ⟨t,scale,_,hit⟩ := spaced_extension slot inc
  refine ⟨t,?_⟩
  rintro i j x y ⟨p,hx,hy⟩
  exact (hit i x p hx).trans (hit j y p hy).symm

theorem extend_representatives {k : ℕ} {width : Layout k} (backbone : Backbone width)
    (pick : Fin k → ℕ) :
    ∃ trace : Trace width, respectsProjection backbone pick trace := by
  apply extend_slots (pickedSlot backbone pick)
  intro i x y p q lt hx hy
  unfold pickedSlot at hx hy
  split at hx
  · rename_i h
    rw [dite_eq_left h] at hy
    exact backbone.increasing i _ x y p q lt hx hy
  · contradiction

end LibraryTrace
