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

def proposal {Ω : Type} [Fintype Ω] (k : Finset Ω → ℝ) : Kernel Ω :=
  heat (fun _ => 1) k

def accept {Ω : Type} (w : Distribution Ω) (x y : Ω) : ℝ :=
  min 1 (w y / w x)

def metropolis {Ω : Type} [Fintype Ω] [DecidableEq Ω] (w : Distribution Ω)
    (Q : Kernel Ω) : Kernel Ω := fun x y =>
  Q x y * accept w x y +
    if y = x then ∑ z, Q x z * (1 - accept w x z) else 0

def separated {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [DecidableEq Ω]
    {n : ℕ} (G : Construction Ω E X R n) (w : Distribution Ω) (g : ℝ) : Prop :=
  (∀ x, 0 < w x) ∧ pmf (normalized w) ∧ stochastic (heat w G.k) ∧
  stationary (heat w G.k) (normalized w) ∧
  (∀ x, tv (run (heat w G.k) x (64*256*n^3)) (normalized w) ≤ 1/8) ∧
  stochastic (metropolis w (proposal G.k)) ∧
  stationary (metropolis w (proposal G.k)) (normalized w) ∧
  (∀ x, tv (run (metropolis w (proposal G.k)) x (128*256*n^4)) (normalized w) ≤ 1/8) ∧
  ∀ P : Kernel Ω, stochastic P → stationary P (normalized w) →
    (∀ y, y ≠ G.lift trap → y ∉ G.boundary → P (G.lift trap) y = 0) →
    ∀ t : ℕ, (t:ℝ) ≤ Real.exp (g/2) →
      1/2 ≤ tv (run P (G.lift trap) t) (normalized w)


end NNISPRGap
