module
public import AlignmentScores.Defs

@[expose] public noncomputable section
namespace AlignmentScoresProof.JC
open AlignmentScores

variable {n : ℕ}

def uniform (p : ℝ) : Tree n → JCParameterTree n
  | .leaf i => .leaf i
  | .fork l r => .fork (uniform p l) p (uniform p r) p

def edges : Tree n → ℕ
  | .leaf _ => 0
  | .fork l r => (edges l + 1) + (edges r + 1)

def good (f : Column n 4) : Tree n → Fin 4 → Prop
  | .leaf i, a => f i = none ∨ f i = some a
  | .fork _ _, _ => True

def change (b a : Fin 4) : ℕ := if b = a then 0 else 1

def childCost (f : Column n 4) (t : Tree n) (a : Fin 4) : ℕ :=
  sInf {m | ∃ b, m = pare f t b + change b a}

def branch (p : ℝ) (A : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  ∑ b, jcTransition p a b * A b

def site (u : JCParameterTree n) (f : Column n 4) : ℝ :=
  (∑ a, jcPartial f u a) / 4

def mass (x : Fin 4) (u : JCParameterTree n) : ℝ :=
  ∑ a, jcPartial (fun _ => some x) u a

def scale (m S : ℕ) : ℝ := (1/4:ℝ)^m * ((m:ℝ)⁻¹)^S

end AlignmentScoresProof.JC
