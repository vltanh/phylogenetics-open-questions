module

public import RobustOrientations.WalkDefs
public import Mathlib

public section

namespace RobustOrientations
open Finset

variable {V E : Type} {G : Graph V E} {d : E → Bool} {x y : V}
    {P Q : Bool → E → Prop} {c : Counts}

theorem traversal_mono (h : Traversal G d P x y c) (allow : ∀ t u, P t u → Q t u) :
    Traversal G d Q x y c := by
  induction h with
  | start => exact .start
  | step e t h _ ih => exact .step e t (allow _ _ h) ih

private def Reached (G : Graph V E) (d : E → Bool) (U : Bool → Finset E) (x y : V) :=
  ∃ j, Traversal G d (fun b u => u ∈ U b) x y j ∧ ∀ b, j b ≤ (U b).card

private theorem reached_mono {U W : Bool → Finset E}
    (h : Reached G d U x y) (incl : ∀ t, U t ⊆ W t) : Reached G d W x y := by
  obtain ⟨j,hj,hsize⟩ := h
  exact ⟨j,traversal_mono hj (fun t _ a => incl t a),
    fun t => (hsize t).trans (card_le_card (incl t))⟩

private theorem spanning (h : Traversal G d P x y c) :
    ∃ U : Bool → Finset E,
      (∀ b e, e ∈ U b → P b e ∧ e ∉ U (!b)) ∧
      (∀ b, (U b).card ≤ c b) ∧ Reached G d U x y ∧
      (∀ b e, e ∈ U b → ∀ t, Reached G d U x (arrive G d e t)) := by
  classical
  induction h with
  | start =>
    exact ⟨fun _ => ∅,by simp,by simp,⟨_,.start,by simp⟩,by simp⟩
  | @step c e t he _ ih =>
    obtain ⟨U,hu,hs,hy,ha⟩ := ih
    by_cases seen : ∃ b, e ∈ U b
    · obtain ⟨b,hb⟩ := seen
      exact ⟨U,hu,fun i => (hs i).trans (Nat.le_add_right _ _),ha _ _ hb t,ha⟩
    have fresh (b) : e ∉ U b := fun mem => seen ⟨_,mem⟩
    let W := fun b => if b = t then insert e (U b) else U b
    have inc (b) : U b ⊆ W b := by
      unfold W
      split
      · exact subset_insert _ _
      · exact Subset.rfl
    have eq (b) : (W b).card = addStep (fun i => (U i).card) t b := by
      unfold W addStep
      split <;> simp [fresh]
    have dest : Reached G d W x (arrive G d e t) := by
      obtain ⟨j,hj,hb⟩ := hy
      refine ⟨_,.step e t (by simp [W]) (traversal_mono hj (fun b _ h => inc b h)),?_⟩
      intro b
      rw [eq]
      exact Nat.add_le_add_right (hb b) _
    have casesW (b u) (h : u ∈ W b) : (b = t ∧ u = e) ∨ u ∈ U b := by
      by_cases hb : b = t <;> simpa [W,hb] using h
    refine ⟨W,?_,?_,dest,?_⟩
    · intro b u h
      rcases casesW _ _ h with ⟨rfl,rfl⟩ | hprior
      · exact ⟨he,by cases b <;> simp [W,fresh]⟩
      · refine ⟨(hu _ _ hprior).1,fun mem => ?_⟩
        rcases casesW _ _ mem with ⟨_,rfl⟩ | mem
        · exact fresh b hprior
        · exact (hu _ _ hprior).2 mem
    · intro b
      rw [eq]
      exact Nat.add_le_add_right (hs b) _
    · intro b u h z
      rcases casesW _ _ h with ⟨rfl,rfl⟩ | h
      · by_cases hz : z = b
        · exact hz.symm ▸ dest
        · have heq : arrive G d u z = depart G d u b := by
            cases z <;> cases b <;> first | rfl | exact (hz rfl).elim
          rw [heq]
          exact reached_mono hy inc
      · exact reached_mono (ha b u h z) inc

theorem trim_traversal (h : Traversal G d P x y c) :
    ∃ U : Bool → Finset E,
      (∀ b e, e ∈ U b → P b e ∧ e ∉ U (!b)) ∧ (∀ b, (U b).card ≤ c b) ∧
      ∃ j, Traversal G d (fun b u => u ∈ U b) x y j ∧ ∀ b, j b ≤ (U b).card := by
  obtain ⟨U,hu,hs,hy,_⟩ := spanning h
  exact ⟨U,hu,hs,hy⟩

end RobustOrientations
