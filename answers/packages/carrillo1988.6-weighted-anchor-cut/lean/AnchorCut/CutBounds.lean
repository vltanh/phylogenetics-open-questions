module
public import AnchorCut.Defs
@[expose] public section
noncomputable section
namespace AnchorCut

lemma isolating_cut_bound (G : Graph n) (f : Fin n → Fin 3)
    (X : Finset (Fin n)) (i : Fin 3) :
    cut G (fun v => if v ∈ X then i else f v) + boundary G (X.filter (fun v => f v = i)) ≤
      cut G f + boundary G X := by
  classical
  induction G with
  | nil => simp [cut,boundary]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;>
      by_cases hfu : f u = i <;> by_cases hfv : f v = i <;>
      simp [cut,boundary,List.filter_cons,hu,hv,hfu,hfv] at ih ⊢ <;>
      (try split_ifs at *) <;> (try simp_all) <;> omega

end AnchorCut
