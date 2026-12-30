module

public import AugistLikelihood.Species
public import AugistLikelihood.TripletDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

private lemma single (a : Fin 5) (f : Finset (Fin 5) → ℝ) (x : ℝ) :
    waitValue tripletGene x {a} f = f {a} := by
  norm_num [waitValue, sum_range_succ, countMass, countTerms, evalTerms, pairs, pathValue]

private lemma pair (a : Finset (Fin 5)) (ha : a.card = 2)
    (f : Finset (Fin 5) → ℝ) (x : ℝ) :
    waitValue tripletGene x a f =
      (1-x) * outcome f (merge tripletGene a a) + x * f a := by
  have hp : a.powersetCard 2 = {a} := by rw [← ha, powersetCard_self]
  norm_num [waitValue, ha, sum_range_succ, countMass, countTerms, evalTerms,
    pairs, prolong, pathValue, hp, Nat.choose_two_right]
  left
  ring

private lemma atRoot (a : Finset (Fin 5)) :
    waitValue tripletGene 0 a (fun b => atom b {4}) =
    history tripletGene (a.card-1) a {4} := by
  rw [branchValue, rootHistory]

private lemma rootTwo :
    history tripletGene 1 {2,3} {4} = 1 := by
  have he : ({2,3} : Finset (Fin 5)).powersetCard 2 = {{2,3}} := by decide
  have hm : merge tripletGene {2,3} {2,3} = some {4} := by decide
  have hc : pairs 2 = 1 := by decide
  simp [history, pathValue, he, hm, hc, outcome, atom]

private lemma rootThree :
    history tripletGene 2 {0,1,2} {4} = 1/3 := by
  have he : ({0,1,2} : Finset (Fin 5)).powersetCard 2 = {{0,1},{0,2},{1,2}} := by decide
  have h₁ : merge tripletGene {0,1,2} {0,1} = some {2,3} := by decide
  have h₂ : merge tripletGene {0,1,2} {0,2} = none := by decide
  have h₃ : merge tripletGene {0,1,2} {1,2} = none := by decide
  have hc : pairs ({0,1,2} : Finset (Fin 5)).card = 3 := by decide
  have h₄ : ({0,1} : Finset (Fin 5)) ∉ ({ {0,2},{1,2}} : Finset (Finset (Fin 5))) := by decide
  have h₅ : ({0,2} : Finset (Fin 5)) ∉ ({ {1,2}} : Finset (Finset (Fin 5))) := by decide
  rw [history, pathValue, he, hc, sum_insert h₄, sum_insert h₅, sum_singleton, h₁, h₂, h₃]
  change (history tripletGene 1 {2,3} {4} + (0 + 0)) / (↑(3:ℕ) : ℝ) = _
  rw [rootTwo]
  norm_num

/-- `thm:triplet` Evaluation of a matching and a discordant rooted triplet from the same merge process. -/
theorem tripletScore (x : ℝ) :
    geneProbability tripletGene 4 (tripletTree x 0 1 2) = 1 - 2*x/3 ∧
    geneProbability tripletGene 4 (tripletTree x 0 2 1) = x/3 := by
  have hp : ({0,1} : Finset (Fin 5)).card = 2 := by decide
  have hq : ({0,2} : Finset (Fin 5)).card = 2 := by decide
  have h₁ : merge tripletGene {0,1} {0,1} = some {3} := by decide
  have h₂ : merge tripletGene {0,2} {0,2} = none := by decide
  have h₃ : ({3} ∪ {2} : Finset (Fin 5)) = {2,3} := by decide
  have h₄ : ({0,2} ∪ {1} : Finset (Fin 5)) = {0,1,2} := by decide
  have h₅ : ({0,1} ∪ {2} : Finset (Fin 5)) = {0,1,2} := by decide
  have h₆ : ({2,3} : Finset (Fin 5)).card - 1 = 1 := by decide
  have h₇ : ({0,1,2} : Finset (Fin 5)).card - 1 = 2 := by decide
  have h₈ : ({0} ∪ {1} : Finset (Fin 5)) = {0,1} := by decide
  have h₉ : ({0} ∪ {2} : Finset (Fin 5)) = {0,2} := by decide
  simp only [geneProbability, tripletTree, enterValue, single, h₈, h₉,
    pair _ hp, pair _ hq, h₁, h₂, outcome, h₃, h₄, h₅, atRoot, h₆, h₇, rootTwo, rootThree]
  constructor <;> ring

end AugistLikelihood
