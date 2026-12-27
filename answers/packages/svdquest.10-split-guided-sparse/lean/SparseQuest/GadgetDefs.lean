module
public import SparseQuest.Model

@[expose] public noncomputable section
namespace SparseQuest

abbrev GadgetTaxon (k : ℕ) := Fin 3 ⊕ Fin k × Fin 3

abbrev GadgetQuery (k : ℕ) := {q : Finset (GadgetTaxon k) // q.card = 4}

end SparseQuest
