module
public import GhostSurvival.Defs

@[expose] public noncomputable section
namespace GhostSurvival
open Finset

structure BasalMixture (X : Type) where
  base : PureRoot X
  recipient : X
  ages : Finset ℝ
  mass : ℝ → ℝ
  older : ∀ g ∈ ages, base.root < g
  nonneg : ∀ g ∈ ages, 0 ≤ mass g
  outside : ∀ g ∉ ages, mass g = 0
  positive : 0 < ∑ g ∈ ages, mass g
  subunit : (∑ g ∈ ages, mass g) < 1

def BasalMixture.total {X : Type} (A : BasalMixture X) := ∑ g ∈ A.ages, A.mass g

def route {X : Type} (M : PureRoot X) (g t : ℝ) :=
  if t ≤ g then 1 else M.ancestral t / M.ancestral g

def mixedSurvival {X : Type} [DecidableEq X] (A : BasalMixture X) (p : Pair X) (t : ℝ) :=
  if A.recipient ∈ p.val then
    (1-A.total) * A.base.native p t + ∑ g ∈ A.ages, A.mass g * route A.base g t
  else A.base.native p t

def transformed {X : Type} (M : PureRoot X) (t : ℝ) := 1/M.ancestral t - 1

def rootAttained {X : Type} (M : PureRoot X) := ∃ p, M.onset p = M.root

def Cutoff {X : Type} {m : ℕ} (reported : Pair X → Fin m → ℝ) (u : ℕ) (h s : ℝ) :=
  ∃ rank : Pair X → ℝ, (∀ p, RankDate (reported p) u (rank p)) ∧
    (∀ p, rank p + h ≤ s) ∧ ∃ p, rank p + h = s

def Rejects {X : Type} {m : ℕ} (reported : Pair X → Fin m → ℝ) (s e : ℝ) :=
  ∃ p q t, s ≤ t ∧ 4*e < |crossProduct (dateSurvival reported) p q s t|

end GhostSurvival
