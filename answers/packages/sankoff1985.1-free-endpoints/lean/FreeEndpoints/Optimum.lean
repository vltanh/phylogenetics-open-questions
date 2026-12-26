module
public import FreeEndpoints.Schedule
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FreeEndpoints
open Finset
open scoped Classical

variable {r : ℕ}

theorem silence (m : Model r) (cols : List (Column r)) :
    (cols.map (columnValue (muted m))).sum = 0 := by
  induction cols with
  | nil => rfl
  | cons c cs ih => simp [ih,columnValue,muted] at *

theorem quiet (m : Model r) (v : Tables r) (hv : recurrences (muted m) v)
    (a b : Positions r) (box : validBox m a b) : v.D a b = 0 := by
  obtain ⟨cols,_,h⟩ := least_member_of_ne_top
    (edit_table_correct (muted m) v hv.1 _ _ box)
    (edit_table_finite (muted m) v hv.1 _ _ box)
  exact h.trans (silence m cols)

theorem muted_value (m : Model r) (f : Fin r → List Arc) (cols : List (Column r)) :
    jointValue (muted m) f cols = ∑ t, foldEnergy m t (f t) := by
  unfold jointValue
  rw [silence,add_zero]
  apply sum_congr rfl
  intro t _
  have gap (p q : ℕ) (cs : List Arc) :
      gapEnergy (muted m) t p q cs = gapEnergy m t p q cs := by
    induction cs generalizing p with
    | nil => rfl
    | cons c cs ih => rw [gapEnergy,gapEnergy,ih]; rfl
  have loop : loopEnergy (muted m) t (f t) = loopEnergy m t (f t) := by
    funext p
    unfold loopEnergy
    split
    · rfl
    · rfl
    · rw [gap]; rfl
  unfold foldEnergy
  rw [loop]

theorem free_optimum (rows : 2 ≤ r) (m : Model r) :
    (∃ v e, tables m v e) ∧
    ∀ v e, tables m v e →
      IsLeast {z | ∃ f a, free m f a ∧ z = jointValue m f a} (result m v e) ∧
      result m v e ≠ ⊤ := by
  obtain ⟨⟨v,hv⟩,correct⟩ := tables_exact rows (muted m)
  obtain ⟨d,hd⟩ := edit_table_exists m v
  refine ⟨⟨v,{v with D := d},hv,hd⟩,?_⟩
  rintro x e ⟨hx,he⟩
  have box : validBox m (fun _ => 1) m.length := fun t => by simp
  have best := edit_table_correct m e he _ _ box
  have fin := edit_table_finite m e he _ _ box
  have other := exterior_table_finite (muted m) x hx (fun _ => 0) (fun _ => Nat.zero_le _)
  obtain ⟨low,hit⟩ := correct x hx
  refine ⟨⟨?_,?_⟩,WithTop.add_ne_top.mpr ⟨other,fin⟩⟩
  · obtain ⟨f,cols,⟨fa,fb,_,_⟩,eq⟩ := hit other
    obtain ⟨a,ha,ed⟩ := least_member_of_ne_top best fin
    refine ⟨f,a,⟨fa,fb,ha⟩,?_⟩
    unfold result
    rw [← eq,muted_value,ed]
    rfl
  · rintro z ⟨f,a,⟨fa,fb,al⟩,rfl⟩
    obtain ⟨cols,ok⟩ := auxiliary ⟨0,by omega⟩ m e he f fa fb
    apply add_le_add
    · exact low.2 (Set.mem_insert_of_mem _
        ⟨f,cols,ok,(muted_value m f cols).symm⟩)
    · exact best.2 (Set.mem_insert_of_mem _ ⟨a,al,rfl⟩)

end FreeEndpoints
