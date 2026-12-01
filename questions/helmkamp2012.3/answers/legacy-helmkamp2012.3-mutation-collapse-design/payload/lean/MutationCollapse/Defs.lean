import Mathlib

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace MutationCollapse

/-- Conditional probability that a site matches, given a uniform latent variable.
For MSC--JC, b=1/4, c=3 exp(-lambda*tau)/4, and U=exp(-E), E~Exp(1). -/
noncomputable def matchChance (b c lam u : ℝ) : ℝ := b + c * u ^ lam

/-- The actual integrated all-match likelihood for a locus with k sites. -/
noncomputable def zeroProb (b c lam : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (matchChance b c lam u) ^ k

noncomputable def coefficient (b c : ℝ) (k j : ℕ) : ℝ :=
  c ^ j * b ^ (k - j) * (k.choose j : ℝ)

noncomputable def momentSum (b c lam : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), coefficient b c k j / (1 + lam * j)

/-- Valid matching channel, including the boundary b+c=1. -/
def Valid (b c lam : ℝ) : Prop :=
  0 ≤ b ∧ 0 < c ∧ b + c ≤ 1 ∧ 0 < lam

noncomputable def survive (b c lam : ℝ) (k : ℕ) : ℝ := 1 - zeroProb b c lam k

noncomputable def collapse {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  1 - ∏ i, (1 - q i)

noncomputable def exposure {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ := ∑ i, q i

/-- A concrete finite joint distribution of the locus zero indicators. -/
noncomputable def indicatorMass {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, if x i then q i else 1 - q i

noncomputable def designRisk {ι : Type*} [Fintype ι]
    (b c lam : ι → ℝ) (k : ι → ℕ) : ℝ :=
  collapse (fun i => zeroProb (b i) (c i) (lam i) (k i))

/-- Multiplicative improvement from adding one site after j extra sites.
The compulsory first site is already present. -/
noncomputable def gain (b c lam : ℝ) (j : ℕ) : ℝ :=
  survive b c lam (j + 2) / survive b c lam (j + 1)

def cells {ι : Type*} [Fintype ι] (a : ι → ℕ) : Finset (Sigma fun _ : ι => ℕ) :=
  Finset.univ.sigma (fun i => Finset.range (a i))

def SelectedDominates {ι : Type*} (R : ι → ℕ → ℝ) (a : ι → ℕ) : Prop :=
  ∀ i j, j < a i → ∀ l, R l (a l) ≤ R i j

noncomputable def bestIndex {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → ℕ → ℝ) (a : ι → ℕ) : ι :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => R i (a i))
    Finset.univ_nonempty)

noncomputable def greedy {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) : ℕ → (ι → ℕ)
  | 0 => fun _ => 0
  | n + 1 =>
      let a := greedy R n
      let i := bestIndex R a
      Function.update a i (a i + 1)

end MutationCollapse
