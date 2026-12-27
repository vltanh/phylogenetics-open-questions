module

public import PathAttachment.StatementRuns

@[expose] public section

noncomputable section

namespace PathAttachment

def rawSlope (t f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (f (j + 1) - f j) / (t (j + 1) - t j)

def decode (n : ℕ) (t f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (1 + rawSlope t f 0) / 2
  else if j < n then (rawSlope t f j - rawSlope t f (j - 1)) / 2
  else if j = n then (1 - rawSlope t f (n - 1)) / 2 else 0

def decodedStem (n : ℕ) (t f : ℕ → ℝ) : ℝ :=
  (f 0 + f n - (t n - t 0)) / 2

end PathAttachment
