module
public import VisibleObstruction.OrchardDefs

@[expose] public section
namespace VisibleObstruction

set_option maxRecDepth 100000
set_option maxHeartbeats 0


/-- (d,a) deletes 7→8 and suppresses 8 and 7. -/
theorem orchard_step01 : OrchardStep (0 : Fin 14) orchard0 orchard1 := by
  exact Or.inr ⟨12,9,7,8,4,6,by decide⟩

/-- (a,e) deletes a and suppresses 6. -/
theorem orchard_step12 : OrchardStep (0 : Fin 14) orchard1 orchard2 := by
  exact Or.inl ⟨9,13,6,5,by decide⟩

/-- (e,b) deletes 3→5 and suppresses 5 and 3. -/
theorem orchard_step23 : OrchardStep (0 : Fin 14) orchard2 orchard3 := by
  exact Or.inr ⟨13,10,3,5,4,2,by decide⟩

/-- (b,c). -/
theorem orchard_step34 : OrchardStep (0 : Fin 14) orchard3 orchard4 := by
  exact Or.inl ⟨10,11,2,1,by decide⟩

/-- (d,e). -/
theorem orchard_step45 : OrchardStep (0 : Fin 14) orchard4 orchard5 := by
  exact Or.inl ⟨12,13,4,1,by decide⟩

/-- (c,e), leaving the planted root-to-e edge. -/
theorem orchard_step56 : OrchardStep (0 : Fin 14) orchard5 orchard6 := by
  exact Or.inl ⟨11,13,1,0,by decide⟩

/-- Every intermediate graph satisfies the literal planted binary degree and
leaf conditions, with a certified topological vertex order. -/
theorem orchard_states_valid :
    OrchardStateValid (0 : Fin 14) orchard0 ∧
    OrchardStateValid (0 : Fin 14) orchard1 ∧
    OrchardStateValid (0 : Fin 14) orchard2 ∧
    OrchardStateValid (0 : Fin 14) orchard3 ∧
    OrchardStateValid (0 : Fin 14) orchard4 ∧
    OrchardStateValid (0 : Fin 14) orchard5 ∧
    OrchardStateValid (0 : Fin 14) orchard6 := by
  decide

theorem orchard_complete_reduction :
    Relation.ReflTransGen (OrchardStep (0 : Fin 14)) orchard0 orchard6 := by
  exact (Relation.ReflTransGen.single orchard_step01).trans
    ((Relation.ReflTransGen.single orchard_step12).trans
    ((Relation.ReflTransGen.single orchard_step23).trans
    ((Relation.ReflTransGen.single orchard_step34).trans
    ((Relation.ReflTransGen.single orchard_step45).trans
      (Relation.ReflTransGen.single orchard_step56)))))

/-- The concrete counterexample lies in the orchard class. -/
theorem orchard_witness : IsOrchard (0 : Fin 14) orchard0 := by
  refine ⟨13, by decide, ?_⟩
  exact orchard_complete_reduction

end VisibleObstruction
