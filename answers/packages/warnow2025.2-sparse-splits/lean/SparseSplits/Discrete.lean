module
public import SparseSplits.Model
@[expose] public noncomputable section
namespace SparseSplits

scoped instance callSpace (n : ℕ) : MeasurableSpace (Call n) := ⊤

end SparseSplits
