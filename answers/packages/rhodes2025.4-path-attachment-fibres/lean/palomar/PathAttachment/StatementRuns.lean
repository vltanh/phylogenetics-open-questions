module

public import PathAttachment.StatementCovers

@[expose] public section

noncomputable section

namespace PathAttachment

structure RunSystem (b n : ℕ) (p : ℕ → ℝ) where
  start : Fin b → ℕ
  length : Fin b → ℕ
  length_pos : ∀ i, 0 < length i
  bound : ∀ i, start i + length i ≤ n + 1
  separated : ∀ i j, i ≠ j →
    start i + length i < start j ∨ start j + length j < start i
  nonneg : ∀ j, 0 ≤ p j
  support : ∀ j, 0 < p j ↔ ∃ i, start i ≤ j ∧ j < start i + length i

def RunSystem.cost {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : ℕ :=
  ∑ i, (R.length i + 1) / 2

abbrev RunSystem.Slot {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) :=
  Σ i : Fin b, Fin ((R.length i + 1) / 2)

def RunSystem.mark {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (z : R.Slot) : ℕ := R.start z.1 + 2 * z.2.val

def RunSystem.edge {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (z : R.Slot) : ℕ := R.start z.1 + min (2 * z.2.val) (R.length z.1 - 2)

def RunSystem.marks {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : Finset ℕ :=
  Finset.univ.image R.mark

def RunSystem.edges {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : Finset ℕ :=
  Finset.univ.image R.edge

end PathAttachment
