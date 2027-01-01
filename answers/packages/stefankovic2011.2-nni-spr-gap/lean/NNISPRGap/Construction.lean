module

public import NNISPRGap.Edits
public import NNISPRGap.Weights

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def share {Ω : Type} (k : Finset Ω → ℝ) (x y : Ω) : Prop :=
  ∃ B, x ∈ B ∧ 0 < k B ∧ y ∈ B

structure Construction (Ω E X R : Type) [Fintype Ω] [Fintype E] [Fintype R] (n : ℕ) where
  D : Classes X R
  edges : Fintype.card E ≤ 2*n
  classes : Fintype.card R ≤ 2*n
  F : Ω → Report E X
  trees : ∀ x, regular n D (F x)
  lift : Core → Ω
  S : Component E D
  U : Component E D
  left : S.f = F (lift trap)
  right : U.f = F (lift mode)
  labels : ∀ i, D.w i = (intensity S i + intensity U i)/2
  k : Finset Ω → ℝ
  bath : blocks n k
  boundary : Finset Ω
  away : lift trap ∉ boundary
  degree : boundary.card ≤ 2*n
  leaf : ∀ T V, validCore T → validCore V →
    leafSPR T V → share k (lift T) (lift V)
  core : ∀ T V, validCore T → validCore V → coreScore V < coreScore T →
    ∀ q : Scale n, edit D q (F (lift T)) (F (lift V))
  neighbor : ∀ x ∈ boundary,
    (∃ T, validCore T ∧ coreNNI trap T ∧ x = lift T) ∨
      ∀ q : Scale n, edit D q (F x) (F (lift trap))
  repair : ∀ x, (∃ T, validCore T ∧ x = lift T) ∨
    ∃ y, share k x y ∧ ∀ q : Scale n, edit D q (F x) (F y)

def separated {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [DecidableEq Ω]
    {n : ℕ} (G : Construction Ω E X R n) (w : Distribution Ω) (g : ℝ) : Prop :=
  (∀ x, 0 < w x) ∧ pmf (normalized w) ∧ stochastic (heat w G.k) ∧
  stationary (heat w G.k) (normalized w) ∧
  (∀ x, tv (run (heat w G.k) x (64*256*n^3)) (normalized w) ≤ 1/8) ∧
  ∀ P : Kernel Ω, stochastic P → stationary P (normalized w) →
    (∀ y, y ≠ G.lift trap → y ∉ G.boundary → P (G.lift trap) y = 0) →
    ∀ t : ℕ, (t:ℝ) ≤ Real.exp (g/2) →
      1/2 ≤ tv (run P (G.lift trap) t) (normalized w)


end NNISPRGap
