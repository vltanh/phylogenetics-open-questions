module
public import EditRadius.Align
@[expose] public noncomputable section
namespace EditRadius



theorem copies_append (u : Word) (a b : ℕ) :
    copies u a ++ copies u b = copies u (a+b) := by
  simp only [copies,List.replicate_add,List.flatten_append]

end EditRadius
