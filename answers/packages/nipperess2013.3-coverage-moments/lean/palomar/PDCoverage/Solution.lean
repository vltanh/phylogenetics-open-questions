module
public import PDCoverage.Crossing
public section

open Finset BigOperators

namespace PDCoverageChallenge
open PDCoverage

variable {Mark Edge : Type*} [DecidableEq Mark]

theorem avoid_probability (population banned : Finset Mark) (depth : ℕ) :
    average population depth (fun s => avoids s banned) =
      avoidProbability population depth banned :=
  PDCoverage.avoid_probability population banned depth

theorem hit_probability (population : Finset Mark) (depth : ℕ)
    (required : List (Finset Mark)) :
    average population depth (fun s => hits s required) =
      hitProbability population depth required :=
  PDCoverage.hit_probability population depth required

theorem pd_mean (population : Finset Mark) (depth : ℕ) (edges : Finset Edge)
    (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    average population depth (pd edges length required) =
      ∑ e ∈ edges, length e * hitProbability population depth (required e) :=
  PDCoverage.pd_mean population depth edges length required

theorem pd_second_moment (population : Finset Mark) (depth : ℕ) (edges : Finset Edge)
    (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    average population depth (fun s => (pd edges length required s) ^ 2) =
      ∑ e ∈ edges, ∑ f ∈ edges,
        length e * length f * hitProbability population depth (required e ++ required f) :=
  PDCoverage.pd_second_moment population depth edges length required

theorem held_out_coverage {Category : Type*} [DecidableEq Category] (population : Finset Mark)
    (category : Mark → Category) (depth : ℕ) :
    heldOutCoverage population category depth =
      1 - (∑ held ∈ population,
        (((population.card - (sameCategory population category held).card).choose depth : ℕ) : ℚ) /
          ((population.card - 1).choose depth : ℚ)) / (population.card : ℚ) :=
  PDCoverage.held_out_coverage population category depth

theorem pd_variance (population : Finset Mark) (depth : ℕ) (feasible : depth ≤ population.card)
    (edges : Finset Edge) (length : Edge → ℚ) (required : Edge → List (Finset Mark)) :
    let mean := ∑ e ∈ edges, length e * hitProbability population depth (required e)
    average population depth (fun s => (pd edges length required s - mean) ^ 2) =
      (∑ e ∈ edges, ∑ f ∈ edges,
        length e * length f * hitProbability population depth (required e ++ required f)) -
        mean ^ 2 :=
  PDCoverage.pd_variance population depth feasible edges length required

theorem coverage_interpolation (low high target : ℚ) (h : low < high)
    (lo : low ≤ target) (hi : target ≤ high) :
    0 ≤ coverageWeight low high target ∧ coverageWeight low high target ≤ 1 ∧
      mix (coverageWeight low high target) low high = target :=
  PDCoverage.coverage_interpolation low high target h lo hi

theorem mixture_variance (t mean₀ mean₁ second₀ second₁ : ℚ) :
    mix t second₀ second₁ - (mix t mean₀ mean₁) ^ 2 =
      mix t (second₀ - mean₀ ^ 2) (second₁ - mean₁ ^ 2) +
        t * (1 - t) * (mean₁ - mean₀) ^ 2 :=
  PDCoverage.mixture_variance t mean₀ mean₁ second₀ second₁

end PDCoverageChallenge

namespace PDCoverageChallenge
open PDCoverage
open scoped Classical

theorem branchMean {A E : Type*} [DecidableEq A] (P : Finset A) (m : ℕ)
    (fit : m ≤ P.card) (es : Finset E) (l : E → ℚ) (D : E → Finset A)
    (sub : ∀ e ∈ es, D e ⊆ P) :
    average P m (pd es l (fun e => rootedRequired (D e))) =
      ∑ e ∈ es, l e * (1 - ((P.card - (D e).card).choose m : ℚ)/(P.card.choose m : ℚ)) :=
  PDCoverage.branchMean P m fit es l D sub

theorem tablePD {A E : Type*} [DecidableEq A] (P : Finset A) (m : ℕ)
    (fit : m ≤ P.card) (es : Finset E) (l : E → ℚ) (D : E → Finset A)
    (sub : ∀ e ∈ es, D e ⊆ P) (present : ∀ e ∈ es, (D e).Nonempty) :
    average P m (pd es l (fun e => rootedRequired (D e))) =
      (∑ e ∈ es, l e) - ∑ e ∈ es.filter (fun e => 1 ≤ (D e).card ∧ (D e).card ≤ P.card - m),
        l e * (((P.card - (D e).card).choose m : ℚ)/(P.card.choose m : ℚ)) :=
  PDCoverage.tablePD P m fit es l D sub present

theorem ratioDrop (a b m : ℕ) (order : a ≤ b) (fit : m < b) :
    (a.choose (m+1):ℚ) / (b.choose (m+1):ℚ) ≤ (a.choose m : ℚ) / b.choose m :=
  PDCoverage.ratioDrop a b m order fit

theorem endBounds (n s d : ℕ) :
    1 - (s:ℚ)/n ≤ endpoint n s d ∧ endpoint n s d ≤ 1 :=
  PDCoverage.endBounds n s d

theorem joint (n s d : ℕ) (hd : 0 < d) (obs u g : ℚ) :
    predict obs u g n 0 = obs ∧ forecast n s d 0 = endpoint n s d :=
  PDCoverage.joint n s d hd obs u g

theorem heldStep {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) (m : ℕ) (fit : m+1 < P.card) :
    heldOutCoverage P c m ≤ heldOutCoverage P c (m+1) :=
  PDCoverage.heldStep P c m fit

theorem lastHeld {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) :
    heldOutCoverage P c (P.card-1) = 1 - (atCount P c 1:ℚ)/P.card :=
  PDCoverage.lastHeld P c

theorem monotoneAxis {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) : Monotone (axis P c) :=
  PDCoverage.monotoneAxis P c

theorem emptyObserved {A C : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) (h : P.Nonempty) : axis P c 0 = 0 :=
  PDCoverage.emptyObserved P c h

theorem fullSample {A : Type*} [DecidableEq A] (P : Finset A) (f : Finset A → ℚ) :
    average P P.card f = f P :=
  PDCoverage.fullSample P f

theorem unitMass {A : Type*} [DecidableEq A] (stop : Finset A → Bool)
    (k : ℕ) (S R : Finset A) :
    run stop (fun _ => 1) ∅ k S R = 1 :=
  PDCoverage.unitMass stop k S R

theorem avoidStop {A : Type*} [DecidableEq A] (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (B : Finset A) (k : ℕ) (S R : Finset A) :
    run stop (fun X => pay X * avoids X B) ∅ k S R =
      run stop pay B k S R * avoids S B :=
  PDCoverage.avoidStop stop pay B k S R

theorem signedStop {A : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (B : Finset A) (D : List (Finset A)) :
    law P stop (fun X => pay X * avoids X B * hits X D) =
      stoppedHit P stop pay B D :=
  PDCoverage.signedStop P stop pay B D

theorem firstStop {A E : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (es : Finset E) (l : E → ℚ) (need : E → List (Finset A)) :
    law P stop (fun X => pay X * pd es l need X) = raw P stop pay es l need :=
  PDCoverage.firstStop P stop pay es l need

theorem secondStop {A E : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (es : Finset E) (l : E → ℚ) (need : E → List (Finset A)) :
    law P stop (fun X => pay X * pd es l need X ^ 2) = squareRaw P stop pay es l need :=
  PDCoverage.secondStop P stop pay es l need

theorem varianceStop {A E : Type*} [DecidableEq A] (P : Finset A) (stop : Finset A → Bool)
    (pay : Finset A → ℚ) (es : Finset E) (l : E → ℚ) (need : E → List (Finset A))
    (pos : 0 < law P stop pay) :
    let μ := raw P stop pay es l need / law P stop pay
    law P stop (fun X => pay X * (pd es l need X - μ)^2) / law P stop pay =
      squareRaw P stop pay es l need / law P stop pay - μ^2 :=
  PDCoverage.varianceStop P stop pay es l need pos

theorem independent {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (p : C → ℚ) (norm : ∑ z, p z = 1) (S T : Finset I) (sep : Disjoint S T)
    (f g : C → ℚ) :
    iid p (fun x => (∏ i ∈ S, f (x i)) * ∏ i ∈ T, g (x i)) =
      (∑ z, p z * f z) ^ S.card * (∑ z, p z * g z) ^ T.card :=
  PDCoverage.independent p norm S T sep f g

theorem heldMiss {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (p : C → ℚ) (norm : ∑ z, p z = 1) (P S : Finset I) (a : I)
    (sub : S ⊆ P) (free : a ∉ S) :
    iid p (fun x => avoids S (sameCategory P x a)) = ∑ z, p z * (1 - p z)^S.card :=
  PDCoverage.heldMiss p norm P S a sub free

theorem coverageUnbiased {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (p : C → ℚ) (norm : ∑ z, p z = 1)
    (P : Finset I) (m : ℕ) (fit : m < P.card) :
    iid p (fun x => heldOutCoverage P x m) = 1 - ∑ z, p z * (1 - p z)^m :=
  PDCoverage.coverageUnbiased p norm P m fit

theorem rootedUnbiased {I E C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (p : C → ℚ) (norm : ∑ z, p z = 1)
    (P : Finset I) (m : ℕ) (fit : m ≤ P.card) (es : Finset E)
    (l : E → ℚ) (D : E → Finset C) :
    iid p (fun x => average P m (pd es l
      (fun e => rootedRequired (P.filter fun i => x i ∈ D e)))) =
        ∑ e ∈ es, l e * (1 - (1 - ∑ z ∈ D e, p z)^m) :=
  PDCoverage.rootedUnbiased p norm P m fit es l D

theorem grouped {A B : Type*} [DecidableEq B] (R : Finset A) (buckets : Finset B)
    (key : A → B) (fit : ∀ i ∈ R, key i ∈ buckets) (v : B → ℚ)
    (size left : B → ℕ) (n : ℕ)
    (mass : ∀ b ∈ buckets, (R.filter fun i => key i = b).card = size b * left b) :
    (∑ i ∈ R, v (key i)) / n = ∑ b ∈ buckets, (size b : ℚ) * left b * v b / n :=
  PDCoverage.grouped R buckets key fit v size left n mass

theorem geometricSteps (a t r : ℚ) (k : ℕ) (u : 0 ≤ t) (lo : 0 ≤ r) (hi : r ≤ 1) :
    let f (m : ℕ) := a - t * r^m
    f k ≤ f (k+1) ∧ f (k+1) ≤ a ∧ f (k+2) - f (k+1) ≤ f (k+1) - f k :=
  PDCoverage.geometricSteps a t r k u lo hi

theorem pdSteps (obs u g : ℚ) (n k : ℕ) (hu : 0 ≤ u) (hg : 0 ≤ g) :
    let f := predict obs u g n
    f k ≤ f (k+1) ∧ f (k+1) ≤ obs + u ∧ f (k+2) - f (k+1) ≤ f (k+1) - f k :=
  PDCoverage.pdSteps obs u g n k hu hg

theorem coverageSteps (n s d k : ℕ) (hd : 0 < d) :
    let f := forecast n s d
    f k ≤ f (k+1) ∧ f (k+1) ≤ 1 ∧ f (k+2) - f (k+1) ≤ f (k+1) - f k :=
  PDCoverage.coverageSteps n s d k hd

theorem crossing {A C E : Type*} [DecidableEq A] [DecidableEq C]
    (P : Finset A) (c : A → C) (q : ℚ) (depth : ℕ → ℚ)
    (es : Finset E) (l : E → ℚ) (need : E → List (Finset A)) :
    let T := threshold c q
    let f := fun X : Finset A => if T X then depth X.card else 0
    let z := law P T f
    let μ := raw P T f es l need / z
    0 < z → law P T (fun X => f X * pd es l need X) / z = μ ∧
      law P T (fun X => f X * (pd es l need X - μ)^2) / z =
        squareRaw P T f es l need / z - μ^2 :=
  PDCoverage.crossing P c q depth es l need

end PDCoverageChallenge
