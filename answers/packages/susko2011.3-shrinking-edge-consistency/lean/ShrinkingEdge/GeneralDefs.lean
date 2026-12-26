import ShrinkingEdge.ModelDefs

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

-- BEGIN SHARED GENERAL DEFINITIONS
abbrev StateMatrix (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

def IsKernel (r : ℕ) (A : StateMatrix r) : Prop := ∀ u, IsLaw (A u)

def rowMarginal (r : ℕ) (H : StateMatrix r) (u : Fin r) : ℝ := ∑ v, H u v

def colMarginal (r : ℕ) (H : StateMatrix r) (v : Fin r) : ℝ := ∑ u, H u v

/-- Joint internal-state law and four arbitrary row-stochastic pendant kernels. -/
def ValidGM (r : ℕ) (H A B C D : StateMatrix r) : Prop :=
  IsLaw (fun h : Fin r × Fin r => H h.1 h.2) ∧
    IsKernel r A ∧ IsKernel r B ∧ IsKernel r C ∧ IsKernel r D

def gmLaw (r : ℕ) (H A B C D : StateMatrix r) (x : Pattern r) : ℝ :=
  ∑ h : Fin r × Fin r, H h.1 h.2 * tensor4 (A h.1) (B h.1) (C h.2) (D h.2) x

def gmTopologyLaw (r : ℕ) (τ : Fin 3) (H A B C D : StateMatrix r) : Pattern r → ℝ :=
  if τ = 0 then gmLaw r H A B C D
  else if τ = 1 then fun x => gmLaw r H A B C D (swap12 r x)
  else fun x => gmLaw r H A B C D (swap13 r x)

def pairJoint (r : ℕ) (p : Pattern r → ℝ) (i j : Fin 4) : StateMatrix r :=
  fun u v => ∑ x, if leaf x i = u ∧ leaf x j = v then p x else 0

def detPair (r : ℕ) (p : Pattern r → ℝ) (i j : Fin 4) : ℝ :=
  Matrix.det (pairJoint r p i j)

def detGap2 (r : ℕ) (p : Pattern r → ℝ) : ℝ :=
  detPair r p 0 1 * detPair r p 2 3 - detPair r p 0 3 * detPair r p 1 2

def detGap3 (r : ℕ) (p : Pattern r → ℝ) : ℝ :=
  detPair r p 0 1 * detPair r p 2 3 - detPair r p 0 2 * detPair r p 1 3

def determinantSignal (r : ℕ) (H A B C D : StateMatrix r) : ℝ :=
  A.det * B.det * C.det * D.det *
    ((∏ u, rowMarginal r H u) * (∏ v, colMarginal r H v) - H.det ^ 2)

def wrongGM (r : ℕ) (q : Pattern r → ℝ) : Prop :=
  ∃ τ : Fin 3, τ ≠ 0 ∧ ∃ H A B C D : StateMatrix r,
    ValidGM r H A B C D ∧ q = gmTopologyLaw r τ H A B C D

def gmRisk (r : ℕ) (H A B C D : StateMatrix r) (n : ℕ) : ℝ :=
  probability (gmLaw r H A B C D) n (badFit (gmLaw r H A B C D) (wrongGM r))

/-- The direct finite marginal of a possibly larger alignment pattern. -/
def quartetMarginal {Ω : Type*} [Fintype Ω] (r : ℕ) (project : Ω → Pattern r)
    (p : Ω → ℝ) (x : Pattern r) : ℝ := ∑ z, if project z = x then p z else 0
-- END SHARED GENERAL DEFINITIONS

end
end ShrinkingEdge
