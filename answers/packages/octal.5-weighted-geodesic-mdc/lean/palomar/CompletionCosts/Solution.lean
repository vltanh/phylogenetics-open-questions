module
public import CompletionCosts.Main
public section

namespace CompletionCostsChallenge
open CompletionCosts
open Finset

section
open CompletionCosts
theorem labels_join {α : Type*} [DecidableEq α] (L R : CompletionCosts.Tree α) :
    labels (.join L R) = labels L ∪ labels R :=
  CompletionCosts.labels_join L R
end

section
open CompletionCosts
theorem labels_leaf {α : Type*} [DecidableEq α] (a : α) : labels (.leaf a) = {a} :=
  CompletionCosts.labels_leaf a
end

section
open CompletionCosts
theorem labels_nonempty {α : Type*} [DecidableEq α] (T : CompletionCosts.Tree α) :
    (labels T).Nonempty :=
  CompletionCosts.labels_nonempty T
end

section
open CompletionCosts
theorem root_clade {α : Type*} [DecidableEq α] (T : CompletionCosts.Tree α) : labels T ∈ clusters T :=
  CompletionCosts.root_clade T
end

section
open CompletionCosts
theorem label_subset {α : Type*} [DecidableEq α] {T : CompletionCosts.Tree α} {C : Finset α}
    (h : C ∈ clusters T) : C ⊆ labels T :=
  CompletionCosts.label_subset h
end

section
open CompletionCosts
theorem cluster_nonempty {α : Type*} [DecidableEq α] {T : CompletionCosts.Tree α} {C : Finset α}
    (h : C ∈ clusters T) : C.Nonempty :=
  CompletionCosts.cluster_nonempty h
end

section
open CompletionCosts
theorem singleton_clade {α : Type*} [DecidableEq α] {T : CompletionCosts.Tree α} {a : α}
    (h : a ∈ labels T) : {a} ∈ clusters T :=
  CompletionCosts.singleton_clade h
end

section
open CompletionCosts
theorem laminar {α : Type*} [DecidableEq α] {T : CompletionCosts.Tree α} (nd : (leafList T).Nodup)
    {A B : Finset α} (ha : A ∈ clusters T) (hb : B ∈ clusters T) (meet : (A ∩ B).Nonempty) :
    A ⊆ B ∨ B ⊆ A :=
  CompletionCosts.laminar nd ha hb meet
end

section
open CompletionCosts
theorem restrictSelf {α : Type*} [DecidableEq α] (g : CompletionCosts.Tree α) :
    restrictClusters g (labels g) = clusters g :=
  CompletionCosts.restrictSelf g
end

section
open CompletionCosts
theorem completionTrans {α : Type*} [DecidableEq α] (S H g G : CompletionCosts.Tree α)
    (sub : labels g ⊆ labels H) (first : restrictClusters H (labels g) = clusters g)
    (second : Completes S H G) : Completes S g G :=
  CompletionCosts.completionTrans S H g G sub first second
end

section
open CompletionCosts
theorem graft {α : Type*} [DecidableEq α] (h : CompletionCosts.Tree α) (x : α) (A : Finset α)
    (fresh : x ∉ labels h) (atA : A ∈ clusters h) (nodup : (leafList h).Nodup) :
    ∃ H : CompletionCosts.Tree α, (leafList H).Nodup ∧ labels H = insert x (labels h) ∧
      restrictClusters H (labels h) = clusters h ∧
      ∀ B ∈ clusters h, (¬ A ⊂ B → B ∈ clusters H) ∧ (A ⊆ B → insert x B ∈ clusters H) :=
  CompletionCosts.graft h x A fresh atA nodup
end

section
open CompletionCosts
theorem upperClade {α : Type*} [DecidableEq α] {g : CompletionCosts.Tree α} {A B : Finset α}
    (ha : A ∈ clusters g) (sub : A ⊆ B) :
    ∃ D ∈ clusters g, A ⊆ D ∧ D ⊆ B ∧
      ∀ E ∈ clusters g, D ⊆ E → E ⊆ B → E = D :=
  CompletionCosts.upperClade ha sub
end

section
open CompletionCosts
theorem insertionChoice {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α) (x : α)
    (species : (leafList S).Nodup) (sub : labels g ⊆ labels S) (hx : x ∈ labels S) :
    ∃ A ∈ clusters g, ∀ C ∈ clusters S,
      (x ∈ C → (C ∩ labels g).Nonempty → A ⊆ C) ∧
      (x ∉ C → ∀ D ∈ clusters g, D ⊆ C → ¬ A ⊂ D) :=
  CompletionCosts.insertionChoice S g x species sub hx
end

section
open CompletionCosts
theorem lineageCover {α : Type*} [DecidableEq α] (T : CompletionCosts.Tree α) (C : Finset α)
    (sub : C ⊆ labels T) :
    ∃ D : Finset (Finset α), D.card = lineageCount T C ∧
      (∀ A ∈ D, A ∈ clusters T ∧ A ⊆ C ∧
        ∀ B ∈ clusters T, A ⊆ B → B ⊆ C → B = A) ∧
      ∀ x ∈ C, ∃ A ∈ D, x ∈ A :=
  CompletionCosts.lineageCover T C sub
end

section
open CompletionCosts
theorem lineagePositive {α : Type*} [DecidableEq α] (T : CompletionCosts.Tree α) (C : Finset α)
    (sub : C ⊆ labels T) (hne : C.Nonempty) : 0 < lineageCount T C :=
  CompletionCosts.lineagePositive T C sub hne
end

section
open CompletionCosts
theorem coverBound {α : Type*} [DecidableEq α] (T : CompletionCosts.Tree α) (C : Finset α)
    (D : Finset (Finset α)) (nd : (leafList T).Nodup) (sub : C ⊆ labels T)
    (member : ∀ A ∈ D, A ∈ clusters T ∧ A ⊆ C)
    (cover : ∀ x ∈ C, ∃ A ∈ D, x ∈ A) : lineageCount T C ≤ D.card :=
  CompletionCosts.coverBound T C D nd sub member cover
end

section
open CompletionCosts
theorem lineageOne {α : Type*} [DecidableEq α] (T : CompletionCosts.Tree α) (C : Finset α)
    (nd : (leafList T).Nodup) (sub : C ⊆ labels T) :
    lineageCount T C = 1 ↔ C ∈ clusters T :=
  CompletionCosts.lineageOne T C nd sub
end

section
open CompletionCosts
theorem lineageZero {α : Type*} [DecidableEq α] (T : CompletionCosts.Tree α) (C : Finset α)
    (sub : C ⊆ labels T) : lineageCount T C = 0 ↔ C = ∅ :=
  CompletionCosts.lineageZero T C sub
end

section
open CompletionCosts
theorem restrictionBound {α : Type*} [DecidableEq α] (g G : CompletionCosts.Tree α)
    (gene : (leafList g).Nodup) (projection : restrictClusters G (labels g) = clusters g)
    (C : Finset α) (sub : C ⊆ labels G) :
    lineageCount g (C ∩ labels g) ≤ lineageCount G C :=
  CompletionCosts.restrictionBound g G gene projection C sub
end

section
open CompletionCosts
theorem lineageLower {α : Type*} [DecidableEq α] (S g G : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) (completion : Completes S g G)
    (C : Finset α) (clade : C ∈ clusters S) :
    max 1 (lineageCount g (C ∩ labels g)) ≤ lineageCount G C :=
  CompletionCosts.lineageLower S g G species gene subset completion C clade
end

section
open CompletionCosts
theorem lineageIdentity {α : Type*} [DecidableEq α] (g : CompletionCosts.Tree α) (C : Finset α)
    (nd : (leafList g).Nodup) (sub : C ⊆ labels g) :
    lineageCount g C + ((clusters g).filter fun A => A ⊆ C ∧ 2 ≤ A.card).card = C.card :=
  CompletionCosts.lineageIdentity g C nd sub
end

section
open CompletionCosts
theorem splitSidesCard {α : Type*} [DecidableEq α] (g : CompletionCosts.Tree α) (nd : (leafList g).Nodup) :
    (splitSides g).card = (labels g).card - 2 :=
  CompletionCosts.splitSidesCard g nd
end

section
open CompletionCosts
theorem insertOptimal {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α) (x : α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (sub : labels g ⊆ labels S) (hx : x ∈ labels S) (fresh : x ∉ labels g) :
    ∃ H : CompletionCosts.Tree α, (leafList H).Nodup ∧ labels H = insert x (labels g) ∧
      restrictClusters H (labels g) = clusters g ∧ ∀ C ∈ clusters S,
        lineageCount H (C ∩ labels H) ≤ max 1 (lineageCount g (C ∩ labels g)) :=
  CompletionCosts.insertOptimal S g x species gene sub hx fresh
end

section
open CompletionCosts
theorem lineageAttains {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    ∃ G : CompletionCosts.Tree α, Completes S g G ∧
      ∀ C ∈ clusters S, lineageCount G C = max 1 (lineageCount g (C ∩ labels g)) :=
  CompletionCosts.lineageAttains S g species gene subset
end

section
open CompletionCosts
theorem mdcOptimal {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) (w : Finset α → ℝ) (nonneg : ∀ C, 0 ≤ w C) :
    ∃ G : CompletionCosts.Tree α, Completes S g G ∧
      mdcCost S G w = (∑ C ∈ (clusters S).erase (labels S),
        w C * ((max 1 (lineageCount g (C ∩ labels g)) : ℝ) - 1)) ∧
      ∀ H : CompletionCosts.Tree α, Completes S g H → mdcCost S G w ≤ mdcCost S H w :=
  CompletionCosts.mdcOptimal S g species gene subset w nonneg
end

section
open CompletionCosts
theorem retainsEligible {α : Type*} [DecidableEq α] (S g G : CompletionCosts.Tree α)
    (gene : (leafList g).Nodup) (comp : Completes S g G)
    (best : ∀ C ∈ clusters S, lineageCount G C = max 1 (lineageCount g (C ∩ labels g))) :
    eligible S g ⊆ splitSides G :=
  CompletionCosts.retainsEligible S g G gene comp best
end

section
open CompletionCosts
theorem onlyEligible {α : Type*} [DecidableEq α] (S g G : CompletionCosts.Tree α)
    (comp : Completes S g G) : splitSides S ∩ splitSides G ⊆ eligible S g :=
  CompletionCosts.onlyEligible S g G comp
end

section
open CompletionCosts
theorem retainAll {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    (∃ G : CompletionCosts.Tree α, Completes S g G ∧ splitSides S ∩ splitSides G = eligible S g) ∧
      ∀ G : CompletionCosts.Tree α, Completes S g G → splitSides S ∩ splitSides G ⊆ eligible S g :=
  CompletionCosts.retainAll S g species gene subset
end

section
open CompletionCosts
theorem retainedPenalty {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup) (sub : labels g ⊆ labels S)
    (w : Finset α → ℝ) (nonneg : ∀ C, 0 ≤ w C) :
    ∃ G : CompletionCosts.Tree α, Completes S g G ∧
      (∑ A ∈ splitSides S \ splitSides G, w A) = ∑ A ∈ splitSides S \ eligible S g, w A ∧
      ∀ H : CompletionCosts.Tree α, Completes S g H →
        (∑ A ∈ splitSides S \ splitSides G, w A) ≤ ∑ A ∈ splitSides S \ splitSides H, w A :=
  CompletionCosts.retainedPenalty S g species gene sub w nonneg
end

section
open CompletionCosts
theorem normalizedResidual {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u z : ι → ℝ) (positive : E.Nonempty)
    (offE : ∀ i, i ∉ E → z i = 0) (total : (∑ i, z i) = ∑ i, u i) :
    let v := redistributed E u
    (∑ i, (u i - z i)^2) = (∑ i, (u i - v i)^2) + ∑ i, (z i - v i)^2 :=
  CompletionCosts.normalizedResidual E u z positive offE total
end

section
open CompletionCosts
theorem normalizedOptimal {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u : ι → ℝ) (positive : E.Nonempty) (nonneg : ∀ i, 0 ≤ u i) :
    let D := ∑ i ∈ Finset.univ \ E, u i
    let v := redistributed E u
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = ∑ i, u i ∧
    (∑ i, (u i - v i)^2) = (∑ i ∈ Finset.univ \ E, (u i)^2) + D^2/(E.card : ℝ) ∧
    (∑ i, |u i - v i|) = 2*D ∧
    ∀ z : ι → ℝ, (∀ i, i ∉ E → z i = 0) → (∀ i, 0 ≤ z i) →
      (∑ i, z i) = (∑ i, u i) →
      (∑ i, (u i - v i)^2) ≤ (∑ i, (u i - z i)^2) ∧
      (∑ i, |u i - v i|) ≤ (∑ i, |u i - z i|) :=
  CompletionCosts.normalizedOptimal E u positive nonneg
end

section
open CompletionCosts
theorem normalizedUnique {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u z : ι → ℝ) (positive : E.Nonempty)
    (offE : ∀ i, i ∉ E → z i = 0) (total : (∑ i, z i) = ∑ i, u i)
    (optimal : (∑ i, (u i - z i)^2) ≤ ∑ i, (u i - redistributed E u i)^2) :
    z = redistributed E u :=
  CompletionCosts.normalizedUnique E u z positive offE total optimal
end

section
open CompletionCosts
theorem normalizedPositive {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E R : Finset ι) (u : ι → ℝ) (same : E.card = R.card)
    (nonneg : ∀ i, 0 ≤ u i) (support : ∀ i ∈ R, 0 < u i) :
    ∀ i ∈ E, 0 < redistributed E u i :=
  CompletionCosts.normalizedPositive E R u same nonneg support
end

section
open CompletionCosts
theorem normalizedGlobal {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E A : Finset ι) (u z : ι → ℝ)
    (positive : E.Nonempty) (same : E.card = A.card) (nonneg : ∀ i, 0 ≤ u i)
    (retain : ∀ i ∈ A, 0 < u i → i ∈ E)
    (offA : ∀ i, i ∉ A → z i = 0) (feasible : ∀ i, 0 ≤ z i)
    (total : (∑ i, z i) = ∑ i, u i) :
    let v := redistributed E u
    (∑ i, (u i - v i)^2) ≤ (∑ i, (u i - z i)^2) ∧
    (∑ i, |u i - v i|) ≤ (∑ i, |u i - z i|) :=
  CompletionCosts.normalizedGlobal E A u z positive same nonneg retain offA feasible total
end

section
open CompletionCosts
theorem faceResidual {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (F : Finset ι) (T P x : β)
    (base : ∀ i ∈ F, coords P i = 0) (vanish : ∀ i ∈ F, coords x i = 0)
    (keep : ∀ i ∉ F, coords P i = coords T i)
    (ambient : (∑ i, (coords T i - coords x i)^2) ≤ (dist T x)^2)
    (segment : (dist T P)^2 = ∑ i ∈ F, (coords T i)^2) :
    (dist T P)^2 + (∑ i, (coords P i - coords x i)^2) ≤ (dist T x)^2 :=
  CompletionCosts.faceResidual coords F T P x base vanish keep ambient segment
end

section
open CompletionCosts
theorem closestFace {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (injective : Function.Injective coords)
    (F : Finset ι) (T P : β) (admissible : Set β) (point : P ∈ admissible)
    (vanish : ∀ x ∈ admissible, ∀ i ∈ F, coords x i = 0)
    (keep : ∀ i ∉ F, coords P i = coords T i)
    (ambient : ∀ x : β, (∑ i, (coords T i - coords x i)^2) ≤ (dist T x)^2)
    (segment : (dist T P)^2 = ∑ i ∈ F, (coords T i)^2) :
    ∀ x ∈ admissible, dist T P ≤ dist T x ∧ (dist T x = dist T P → x = P) :=
  CompletionCosts.closestFace coords injective F T P admissible point vanish keep ambient segment
end

section
open CompletionCosts
theorem positiveFace {ι β : Type*} [DecidableEq ι] [Fintype ι] [MetricSpace β]
    (coords : β → ι → ℝ) (injective : Function.Injective coords)
    (R E : Finset ι) (same : E.card = R.card)
    (T P : β) (admissible : Set β) (point : P ∈ admissible)
    (nonneg : ∀ i, 0 ≤ coords T i) (support : ∀ i, i ∈ R ↔ 0 < coords T i)
    (vanish : ∀ x ∈ admissible, ∀ i ∈ R \ E, coords x i = 0)
    (keep : ∀ i ∉ R \ E, coords P i = coords T i)
    (ambient : ∀ x : β, (∑ i, (coords T i - coords x i)^2) ≤ (dist T x)^2)
    (segment : (dist T P)^2 = ∑ i ∈ R \ E, (coords T i)^2)
    (extend : ∀ ε : ℝ, 0 < ε → ∃ x ∈ admissible,
      (∀ i, coords x i = if i ∈ E \ R then ε else coords P i) ∧
      (dist P x)^2 = ∑ i, (coords P i - coords x i)^2) :
    let strict := {x ∈ admissible | (univ.filter fun i => 0 < coords x i).card = R.card}
    IsGLB ((dist T ·) '' strict) (dist T P) ∧
    ((∃ x ∈ strict, dist T x = dist T P) ↔ R \ E = ∅) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x ∈ strict, (univ.filter fun i => 0 < coords x i) = E ∧
      dist P x = ε * Real.sqrt ((E \ R).card : ℝ) ∧
      dist T x ≤ dist T P + ε * Real.sqrt ((E \ R).card : ℝ) :=
  CompletionCosts.positiveFace coords injective R E same T P admissible point nonneg support vanish keep ambient segment extend
end

section
open CompletionCosts
theorem projectionBound {α : Type*} [DecidableEq α] (S G : CompletionCosts.Tree α)
    (U : Finset α) (inside : U ⊆ labels S) :
    let P := fun T : CompletionCosts.Tree α => (restrictClusters T U).filter fun A => 2 ≤ A.card ∧ A ≠ U
    (P S \ P G).card ≤ (splitSides S \ splitSides G).card :=
  CompletionCosts.projectionBound S G U inside
end

section
open CompletionCosts
theorem placementDiameter {α : Type*} [DecidableEq α] (S G H : CompletionCosts.Tree α)
    (U : Finset α) (inside : U ⊆ labels S) (same : labels G = labels S)
    (D : ℕ) (nearG : (splitSides G \ splitSides S).card ≤ D)
    (nearH : (splitSides S \ splitSides H).card ≤ D) :
    let P := fun T : CompletionCosts.Tree α => (restrictClusters T U).filter fun A => 2 ≤ A.card ∧ A ≠ U
    (P G \ P H).card ≤ 2 * D :=
  CompletionCosts.placementDiameter S G H U inside same D nearG nearH
end

section
open CompletionCosts
theorem matchingLower {ι : Type*} [DecidableEq ι] (R E : Finset ι) (cost : ι → ι → ℝ)
    (nonneg : ∀ i ∈ R, ∀ j ∈ E, 0 ≤ cost i j)
    (lower : ∀ i ∈ R, ∀ j ∈ E, i ≠ j → 1 ≤ cost i j)
    (f : ι → ι) (into : ∀ i ∈ R, f i ∈ E) :
    ((R \ E).card : ℝ) ≤ ∑ i ∈ R, cost i (f i) :=
  CompletionCosts.matchingLower R E cost nonneg lower f into
end

section
open CompletionCosts
theorem matchingUpper {ι : Type*} [DecidableEq ι] (R E : Finset ι)
    (size : R.card = E.card) (cost : ι → ι → ℝ) (D : ℝ)
    (zero : ∀ i ∈ R ∩ E, cost i i = 0)
    (bound : ∀ i ∈ R, ∀ j ∈ E, cost i j ≤ D) :
    ∃ f : ι → ι, Set.InjOn f ↑R ∧ R.image f = E ∧ (∀ i ∈ R ∩ E, f i = i) ∧
      ∑ i ∈ R, cost i (f i) ≤ D * (R \ E).card :=
  CompletionCosts.matchingUpper R E size cost D zero bound
end

section
open CompletionCosts
theorem splitMoveBounds {α : Type*} [DecidableEq α] (X A B : Finset α)
    (sa : A ⊆ X) (sb : B ⊆ X) :
    let n := X.card + 1
    let d := ((A \ B) ∪ (B \ A)).card
    (A = B → min d (n - d) = 0) ∧ (A ≠ B → 1 ≤ min d (n - d)) ∧
      min d (n - d) ≤ n / 2 :=
  CompletionCosts.splitMoveBounds X A B sa sb
end

section
open CompletionCosts
theorem matchingApprox {α : Type*} [DecidableEq α] (S g : CompletionCosts.Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    let n := (labels S).card + 1
    let cost := fun A B : Finset α =>
      let d := ((A \ B) ∪ (B \ A)).card
      min d (n - d)
    ∃ G : CompletionCosts.Tree α, Completes S g G ∧ splitSides S ∩ splitSides G = eligible S g ∧
      ∃ f : Finset α → Finset α, Set.InjOn f ↑(splitSides S) ∧
        (splitSides S).image f = splitSides G ∧
        (∀ A ∈ splitSides S ∩ splitSides G, f A = A) ∧
        ∀ H : CompletionCosts.Tree α, Completes S g H →
          ∀ h : Finset α → Finset α, (∀ A ∈ splitSides S, h A ∈ splitSides H) →
            ∑ A ∈ splitSides S, cost A (f A) ≤ (n / 2) * ∑ A ∈ splitSides S, cost A (h A) :=
  CompletionCosts.matchingApprox S g species gene subset
end

section
open CompletionCosts
theorem quartetJoint {α β γ : Type*} (M : Finset α) (edges : Finset β)
    (family : Finset γ) (p : γ → α → β) (c : α → β → ℕ)
    (nonempty : edges.Nonempty)
    (realize : ∀ a : α → β, (∀ x ∈ M, a x ∈ edges) →
      ∃ G ∈ family, ∀ x ∈ M, p G x = a x) :
    ∃ g ∈ family, ∀ x ∈ M, p g x ∈ edges ∧ ∀ e ∈ edges, c x (p g x) ≤ c x e :=
  CompletionCosts.quartetJoint M edges family p c nonempty realize
end

section
open CompletionCosts
theorem quartetCertificate {α β γ : Type*} (M : Finset α) (edges : Finset β)
    (family : Finset γ) (p : γ → α → β) (c : α → β → ℕ)
    (loss residual : γ → ℕ) (fixed B : ℕ) (g : γ) (feasible : g ∈ family)
    (legal : ∀ G ∈ family, ∀ x ∈ M, p G x ∈ edges)
    (minimum : ∀ x ∈ M, ∀ e ∈ edges, c x (p g x) ≤ c x e)
    (decomposition : ∀ G ∈ family,
      loss G = fixed + (∑ x ∈ M, c x (p G x)) + residual G)
    (cap : ∀ G ∈ family, residual G ≤ B) :
    let L := fixed + ∑ x ∈ M, c x (p g x)
    let excess := fun (G : γ) (x : α) => c x (p G x) - c x (p g x)
    (∀ G ∈ family, L ≤ loss G ∧
      loss G = L + (∑ x ∈ M, excess G x) + residual G) ∧
    loss g ≤ L + B ∧
    (∀ G ∈ family, loss g ≤ loss G + B) ∧
    ∀ incumbent ∈ family, ∀ G ∈ family, loss G ≤ loss incumbent →
      (∑ x ∈ M, excess G x) ≤ loss incumbent - L ∧
      ∀ x ∈ M, excess G x ≤ loss incumbent - L :=
  CompletionCosts.quartetCertificate M edges family p c loss residual fixed B g feasible legal minimum decomposition cap
end

section
open CompletionCosts
theorem quartetMovement {α β γ : Type*} (M : Finset α) (family : Finset γ)
    (p : γ → α → β) (c : α → β → ℕ) (loss residual : γ → ℕ)
    (fixed b : ℕ) (d : β → β → ℕ) (g : γ)
    (decomposition : ∀ G ∈ family,
      loss G = fixed + (∑ x ∈ M, c x (p G x)) + residual G)
    (separate : ∀ G ∈ family, ∀ x ∈ M,
      b * d (p g x) (p G x) ≤ c x (p g x) + c x (p G x)) :
    ∀ incumbent ∈ family, ∀ G ∈ family, loss G ≤ loss incumbent →
      b * (∑ x ∈ M, d (p g x) (p G x)) ≤
      (∑ x ∈ M, c x (p g x)) + (loss incumbent - fixed) :=
  CompletionCosts.quartetMovement M family p c loss residual fixed b d g decomposition separate
end

section
open CompletionCosts
theorem quartetTriples {ι : Type*} (I : Finset ι) (size : ι → ℕ) (d r : ℕ)
    (blocks : I.card = d + 2) (total : (∑ i ∈ I, size i) = r)
    (positive : ∀ i ∈ I, 0 < size i) :
    d * (r - 2) + d.choose 3 + (r - d - 2) * d.choose 2 ≤
      ∑ A ∈ I.powersetCard 3, ∏ i ∈ A, size i :=
  CompletionCosts.quartetTriples I size d r blocks total positive
end

end CompletionCostsChallenge
