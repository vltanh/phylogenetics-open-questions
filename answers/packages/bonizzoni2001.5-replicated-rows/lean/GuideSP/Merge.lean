module
public import GuideSP.Frames
public import GuideSP.Guarantee
@[expose] public noncomputable section
namespace GuideSP
open Finset
open scoped Classical

variable {G A I : Type}

lemma visible_app (b : G) (g : A) (r s : List (G × A)) :
    visible b g (r++s) = visible b g r ++ visible b g s := by
  simp [visible]

lemma view_app (i : I) (r s : List (G × (I → A))) :
    view i (r++s) = view i r ++ view i s := by
  simp [view]

lemma empty_run (b : G) (g : A) (r : List A) :
    visible b g (r.map (fun _ => (b,g))) = [] := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [visible] at ih ⊢

lemma oneSlot (b : G) (g : A) (i : I) (rows : List I)
    (unique : rows.Nodup) (slot : I → List A) :
    visible b g (view i (privateSlot b g rows slot)) =
      if i ∈ rows then visible b g ((slot i).map (fun a => (b,a))) else [] := by
  induction rows with
  | nil => simp [privateSlot,view,visible]
  | cons j rows ih =>
    have u := List.nodup_cons.mp unique
    rw [show privateSlot b g (j :: rows) slot =
        ((slot j).map fun a => (b,fun k => if j = k then a else g)) ++
        privateSlot b g rows slot from List.flatMap_cons]
    rw [view_app,visible_app,ih u.2]
    by_cases h : j = i
    · subst j
      simp [view,Function.comp_def,u.1]
    simp [view,Function.comp_def,h,Ne.symm h]
    simpa using empty_run b g (slot j)

theorem preserve (b : G) (g : A) (rows : List I) (unique : rows.Nodup)
    (T : List (Frame G A I)) (i : I) (hi : i ∈ rows) :
    visible b g (view i (merged b g rows T)) = visible b g (extension b i T) := by
  induction T with
  | nil => simp [merged,view,extension]
  | cons t ts ih =>
    rw [show merged b g rows (t::ts) =
        (privateSlot b g rows t.slot ++ [(t.guide,t.letter)]) ++ merged b g rows ts
        from List.flatMap_cons]
    rw [show extension b i (t::ts) =
        ((t.slot i).map (fun a => (b,a)) ++ [(t.guide,t.letter i)]) ++ extension b i ts
        from List.flatMap_cons]
    rw [view_app,visible_app,ih,view_app,visible_app,oneSlot b g i rows unique,ite_eq_left hi,
      visible_app b g (_ ++ _) _,visible_app]
    rfl

end GuideSP
