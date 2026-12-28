module

public import AggregateSplits.SiteDefs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

def previous {t : ℕ} (i : Fin t) : Fin t :=
  ⟨(i.val + t - 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def circularCoefficient {t : ℕ} (D : Fin t → Fin t → ℝ) (i j : Fin t) : ℝ :=
  (D i j + D (previous i) (previous j) - D i (previous j) - D (previous i) j) / 2

def splitColumn {t : ℕ} (i j : Fin t) (a b : Fin t) : ℝ :=
  if (i ≤ a ∧ a < j) ↔ (i ≤ b ∧ b < j) then 0 else 1

def circularSums {t : ℕ} (b : Fin t → Fin t → ℝ) (u v : Fin t) :=
  ∑ i, ∑ j, if i < j then b i j * splitColumn i j u v else 0

def simultaneousCircle {t : ℕ} (x μ : Fin t × Fin t → ℝ) (r : ℝ) : Prop :=
  ∀ π : Equiv.Perm (Fin t), ∀ b, (∀ i j, μ (π i,π j) = circularSums b i j) →
    ∀ i j, i < j → |circularCoefficient (fun a c => x (π a,π c)) i j - b i j| ≤ 2*r

end AggregateSplits
