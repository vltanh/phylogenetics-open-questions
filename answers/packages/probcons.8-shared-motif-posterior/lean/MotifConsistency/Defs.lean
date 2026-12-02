import Mathlib

open scoped BigOperators

namespace MotifConsistency

structure Law (X : Type) [Fintype X] where
  weight : X → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

structure PanelModel (S U J W : Type) [Fintype U] [Fintype J] [Fintype W] where
  prior : Law U
  prior_pos : ∀ u, 0 < prior.weight u
  starts : S → U → Law J
  emission : S → U → J → Law W

variable {S U J W : Type} [Fintype S] [Fintype U] [Fintype J] [Fintype W]

noncomputable def localMass (model : PanelModel S U J W) (x : S → W) (s : S) (u : U) :
    ℝ :=
  ∑ j, (model.starts s u).weight j * (model.emission s u j).weight (x s)

noncomputable def wordMass (model : PanelModel S U J W) (x : S → W) (s : S) : ℝ :=
  ∑ u, model.prior.weight u * localMass model x s u

noncomputable def independentMass (model : PanelModel S U J W) (x : S → W) : ℝ :=
  ∏ s, wordMass model x s

noncomputable def sharedMass (model : PanelModel S U J W) (x : S → W) : ℝ :=
  ∑ u, model.prior.weight u * ∏ s, localMass model x s u

noncomputable def localPosterior (model : PanelModel S U J W) (x : S → W)
    (s : S) (u : U) (j : J) : ℝ :=
  model.prior.weight u * (model.starts s u).weight j *
    (model.emission s u j).weight (x s) / wordMass model x s

noncomputable def labelPosterior (model : PanelModel S U J W) (x : S → W)
    (s : S) (u : U) : ℝ :=
  ∑ j, localPosterior model x s u j

noncomputable def contractionTerm (prior : U → ℝ) (q : S → U → ℝ) (u : U) : ℝ :=
  (∏ s, q s u) / prior u ^ (Fintype.card S - 1)

noncomputable def contraction (prior : U → ℝ) (q : S → U → ℝ) : ℝ :=
  ∑ u, contractionTerm prior q u

noncomputable def sharedPlacementMass (model : PanelModel S U J W) (x : S → W)
    (u : U) (starts : S → J) : ℝ :=
  model.prior.weight u *
    ∏ s, (model.starts s u).weight (starts s) * (model.emission s u (starts s)).weight (x s)

noncomputable def sparseContraction [DecidableEq U] (prior : U → ℝ) (q : S → U → ℝ)
    (kept : S → Finset U) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u => ∀ s, u ∈ kept s), contractionTerm prior q u

noncomputable def omittedMass [DecidableEq U] (q : S → U → ℝ) (kept : S → Finset U)
    (s : S) : ℝ :=
  ∑ u ∈ Finset.univ \ kept s, q s u

variable {C X : Type} [Fintype C] [Fintype X]

def Supported {Y : Type} [Fintype Y] (null alt : Law Y) : Prop :=
  ∀ y, null.weight y = 0 → alt.weight y = 0

noncomputable def ratio {Y : Type} [Fintype Y] (null alt : Law Y) (y : Y) : ℝ :=
  alt.weight y / null.weight y

noncomputable def sumPanel (law : Law (C × X)) (x : X) : ℝ :=
  ∑ c, law.weight (c, x)

noncomputable def conditionalMeanRatio (null alt : Law (C × X)) (x : X) : ℝ :=
  (∑ c, null.weight (c, x) * ratio null alt (c, x)) / sumPanel null x

noncomputable def testMean {Y : Type} [Fintype Y] (law : Law Y) (test : Y → ℝ) : ℝ :=
  ∑ y, law.weight y * test y

noncomputable def cutoff {Y : Type} [Fintype Y] (null alt : Law Y) (t : ℝ) (y : Y) : ℝ := by
  classical
  exact if t < ratio null alt y then 1 else 0

abbrev Word2 := Bool × Bool
abbrev WordPair := Word2 × Word2

noncomputable def prototypePrior (context u : Bool) : ℝ :=
  if context = u then 3/4 else 1/4

noncomputable def matchEmission (u a : Bool) : ℝ :=
  if u = a then 3/4 else 1/4

noncomputable def placedLetterMass (u : Bool) (x : Word2) : ℝ :=
  (matchEmission u x.1 + matchEmission u x.2) / 4

noncomputable def exampleWordMass (context : Bool) (x : Word2) : ℝ :=
  ∑ u, prototypePrior context u * placedLetterMass u x

noncomputable def exampleNull (context : Bool) (words : WordPair) : ℝ :=
  (1/2) * exampleWordMass context words.1 * exampleWordMass context words.2

noncomputable def exampleAlt (context : Bool) (words : WordPair) : ℝ :=
  (1/2) * ∑ u, prototypePrior context u * placedLetterMass u words.1 * placedLetterMass u words.2

noncomputable def detectRare (context : Bool) (words : WordPair) : ℝ :=
  if words = ((!context, !context), (!context, !context)) then 1 else 0

noncomputable def exampleMean (mass : Bool → WordPair → ℝ) (test : Bool → WordPair → ℝ) : ℝ :=
  ∑ c, ∑ words, mass c words * test c words

end MotifConsistency
