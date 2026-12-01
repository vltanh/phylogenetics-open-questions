module
public import NelpRecognition.Defs
import all NelpRecognition.Defs
@[expose] public section
namespace NelpRecognitionOriginalFidelity
open NelpRecognition

/-- The original root definition, including its original omega proof. -/
def originalRoot (n : ℕ) : Vertex n := .inl ⟨0, by omega⟩
def originalTerminal (n : ℕ) : Vertex n := .inr ⟨n, by omega⟩
def originalChildren {n : ℕ} : Vertex n → Finset (Vertex n)
  | .inr _ => ∅
  | .inl i =>
      if h : i.val < n then
        {.inl ⟨i.val + 1, by omega⟩, .inr ⟨i.val, by omega⟩}
      else
        {.inr ⟨n, by omega⟩, .inr ⟨n + 1, by omega⟩}
def originalParent {n : ℕ} : Vertex n → Option (Vertex n)
  | .inl i => if h : i.val = 0 then none else some (.inl ⟨i.val - 1, by omega⟩)
  | .inr j => some (.inl ⟨min j.val n, by omega⟩)

/-- Proof-field replacements preserve the original data by definitional equality. -/
theorem root_unchanged (n : ℕ) : root n = originalRoot n := rfl
theorem terminal_unchanged (n : ℕ) : terminal n = originalTerminal n := rfl
theorem children_unchanged (n : ℕ) : @children n = @originalChildren n := rfl
theorem parent_unchanged (n : ℕ) : @parent n = @originalParent n := rfl

end NelpRecognitionOriginalFidelity
#print axioms NelpRecognitionOriginalFidelity.root_unchanged
#print axioms NelpRecognitionOriginalFidelity.terminal_unchanged
#print axioms NelpRecognitionOriginalFidelity.children_unchanged
#print axioms NelpRecognitionOriginalFidelity.parent_unchanged
