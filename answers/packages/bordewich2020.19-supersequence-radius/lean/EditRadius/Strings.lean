module
public import EditRadius.Clique
@[expose] public noncomputable section
namespace EditRadius
open Finset

theorem private_symbol (r : Row) (m : ℕ) (h : 3 ≤ m) :
    ∃ i < m, rowText r i = .inr r := by
  rcases r with ⟨u,j⟩|⟨e|n⟩
  · by_cases e : u.1 = 0
    · exact ⟨1,by omega,by simp [rowText,e]⟩
    exact ⟨0,by omega,by simp [rowText,Ne.symm e]⟩
  · exact ⟨0,by omega,by simp [rowText]⟩
  · exact ⟨0,by omega,rfl⟩

/-- **Theorem C** (`ext:hard`). Different rows with private fillers have different texts at length at least three. -/
theorem distinct_rows (m : ℕ) (h : 3 ≤ m) (r s : Row)
    (same : ∀ i < m, rowText r i = rowText s i) : r = s := by
  obtain ⟨i,hi,x⟩ := private_symbol r m h
  rw [same i hi] at x
  rcases s with ⟨u,j⟩|⟨e|n⟩ <;> simp [rowText] at x
  all_goals grind

/-- **Theorem C** (`ext:hard`). Every minimizing text has an input at full distance. -/
theorem exact_radius (k : ℕ) (V : Finset ℕ) (G : Edges) (hv : V.Nonempty)
    (l : ℕ) (x : Text)
    (opt : ∀ j y, priced l (k+1) x (instanceRows k V G) ≤ priced j (k+1) y (instanceRows k V G)) :
    ∃ r ∈ instanceRows k V G, edit l (k+1) x (rowText r) = k+1 := by
  obtain ⟨v,hv⟩ := hv
  have h : assignment (k+1) V (fun _ => v) := fun _ _ => hv
  have t := choice_price G h
  have u := opt (k+1) (choiceText (fun _ => v))
  obtain ⟨rfl,f,hf,hx⟩ := force_code (k:=k) (l:=l) (x:=x) (G:=G) (V:=V) (by omega)
  let a : Row := .inr (.inr 0)
  have e := priced_ext hx (k+1) {a}
  simp only [priced,sum_singleton] at e
  refine ⟨a,?_,e.trans (blank_gain _ _ _)⟩
  simp [a,instanceRows,corpus,padding]

end EditRadius
