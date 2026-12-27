module
public import SparseQuest.Main
public section

namespace SparseQuestChallenge
open SparseQuest
open Finset MeasureTheory ProbabilityTheory

section
open SparseQuest
theorem compatibleCard {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (Y : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (compatible : CompatibleSet Y) (valid : ∀ A ∈ Y, ValidSplit V r A) :
    Y.card ≤ V.card - 3 :=
  SparseQuest.compatibleCard V r Y inV enough compatible valid
end

section
open SparseQuest
theorem binaryMaximal {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (T Y : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ Y) (compatible : CompatibleSet Y)
    (valid : ∀ A ∈ Y, ValidSplit V r A) : Y = T :=
  SparseQuest.binaryMaximal V r T Y inV enough binary contained compatible valid
end

section
open SparseQuest
theorem cross_conflict {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (T U : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (treeT : BinarySystem V r T) (treeU : BinarySystem V r U) (diff : U ≠ T) :
    ∃ A ∈ T, ∃ B ∈ U, Conflict A B :=
  SparseQuest.cross_conflict V r T U inV enough treeT treeU diff
end

section
open SparseQuest
theorem compatible_restrictions {α : Type*} [DecidableEq α] (A B q : Finset α)
    (u v : Resolution α) (h : ¬ Conflict A B) (ha : restrictSplit A q = some u)
    (hb : restrictSplit B q = some v) : u = v :=
  SparseQuest.compatible_restrictions A B q u v h ha hb
end

section
open SparseQuest
theorem anchorWitness {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (A B : Split α) (inV : r ∈ V)
    (validA : ValidSplit V r A) (validB : ValidSplit V r B)
    (cross : Conflict A B) :
    ∃ q ⊆ V, q.card = 4 ∧ r ∈ q ∧ Witnesses q A B :=
  SparseQuest.anchorWitness V r A B inV validA validB cross
end

section
open SparseQuest
theorem anchoredResolution {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T : Finset (Split α)) (binary : BinarySystem V r T) (q : Finset α)
    (sub : q ⊆ V) (four : q.card = 4) (anchor : r ∈ q) :
    ∃ u : Resolution α, Displays T (q, u) :=
  SparseQuest.anchoredResolution V r T binary q sub four anchor
end

section
open SparseQuest
theorem totalResolution {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T : Finset (Split α)) (inV : r ∈ V) (binary : BinarySystem V r T) (q : Finset α)
    (sub : q ⊆ V) (four : q.card = 4) : ∃ u : Resolution α, Displays T (q, u) :=
  SparseQuest.totalResolution V r T inV binary q sub four
end

section
open SparseQuest
theorem exactAdaptive {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) :
    (∃ qs : List (Query α), Trace r T X qs T) ∧
    ∀ (qs : List (Query α)) (Y : Finset (Split α)),
      Trace r T X qs Y → CompatibleSet Y →
        Y = T ∧ qs.length ≤ X.card - (V.card - 3) ∧ (qs.map Prod.fst).Nodup ∧
        ∀ U : Finset (Split α), BinarySystem V r U → U ⊆ X → U ≠ T →
          score U qs < score T qs :=
  SparseQuest.exactAdaptive V r X T inV enough binary contained valid
end

section
open SparseQuest
theorem streamStack {α : Type*} [DecidableEq α] (V : Finset α)
    (live : Finset (Split α)) (x : α) (inside : x ∈ V) (stack : List (Split α))
    (ordered : stack.Pairwise (fun A B => A.card ≤ B.card))
    (covers : ∀ A ∈ live, A ∈ stack ↔ x ∈ A) :
    let top := (stack.find? fun A => decide (A ∈ live)).getD V
    top ∈ insert V live ∧ x ∈ top ∧ ∀ B ∈ live, x ∈ B → top.card ≤ B.card :=
  SparseQuest.streamStack V live x inside stack ordered covers
end

section
open SparseQuest
theorem streamConflict {α : Type*} [DecidableEq α] (V : Finset α)
    (live : Finset (Split α)) (S : Split α) (top : α → Split α)
    (inside : S ⊆ V) (within : ∀ A ∈ live, A ⊆ V)
    (compat : CompatibleSet live) (order : ∀ A ∈ live, S.card ≤ A.card)
    (tops : ∀ x ∈ S, top x ∈ insert V live ∧ x ∈ top x ∧
      ∀ A ∈ live, x ∈ A → (top x).card ≤ A.card)
    (x y : α) (hx : x ∈ S) (hy : y ∈ S)
    (diff : top x ≠ top y) (smaller : (top x).card ≤ (top y).card) :
    top x ∈ live ∧ Conflict (top x) S :=
  SparseQuest.streamConflict V live S top inside within compat order tops x y hx hy diff smaller
end

section
open SparseQuest
theorem streamTop {α : Type*} [DecidableEq α] (V : Finset α)
    (live : Finset (Split α)) (S : Split α) (top : α → Split α)
    (inside : S ⊆ V) (within : ∀ A ∈ live, A ⊆ V)
    (compat : CompatibleSet live) (order : ∀ A ∈ live, S.card ≤ A.card)
    (tops : ∀ x ∈ S, top x ∈ insert V live ∧ x ∈ top x ∧
      ∀ A ∈ live, x ∈ A → (top x).card ≤ A.card) :
    (∀ x ∈ S, ∀ y ∈ S, top x = top y) ↔ CompatibleSet (insert S live) :=
  SparseQuest.streamTop V live S top inside within compat order tops
end

section
open SparseQuest
theorem streamLoses {α : Type*} [DecidableEq α] (X : Finset (Split α))
    (A B : Split α) (o : Query α) (ha : A ∈ X) (hb : B ∈ X)
    (wit : Witnesses o.1 A B) :
    screenPair X A B o ⊂ X ∧
      ∀ C ∈ X, C ∉ screenPair X A B o →
        (C = A ∨ C = B) ∧ ∃ u, restrictSplit C o.1 = some u ∧ u ≠ o.2 :=
  SparseQuest.streamLoses X A B o ha hb wit
end

section
open SparseQuest
theorem streamInvariant {α : Type*} [DecidableEq α] (r : α)
    (X T Y : Finset (Split α)) (qs : List (Query α))
    (run : PairTrace r T X qs Y) (compat : CompatibleSet T) (contained : T ⊆ X) :
    T ⊆ Y ∧ Y ⊆ X ∧ qs.length + Y.card ≤ X.card ∧
    (∀ o ∈ qs, r ∈ o.1 ∧ Displays T o) ∧
    ∀ U : Finset (Split α), CompatibleSet U → U ⊆ X → (∀ o ∈ qs, Displays U o) → U ⊆ Y :=
  SparseQuest.streamInvariant r X T Y qs run compat contained
end

section
open SparseQuest
theorem streamExists {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X T : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) :
    ∃ qs, PairTrace r T X qs T :=
  SparseQuest.streamExists V r X T inV enough binary contained valid
end

section
open SparseQuest
theorem streamRecovery {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X T Y : Finset (Split α)) (qs : List (Query α))
    (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A)
    (run : PairTrace r T X qs Y) (terminal : CompatibleSet Y) :
    Y = T ∧ qs.length + Y.card ≤ X.card ∧ qs.length ≤ X.card - (V.card - 3) ∧
    (qs.dedup.map Prod.fst).Nodup ∧
    ∀ U : Finset (Split α), BinarySystem V r U → U ⊆ X → U ≠ T →
      score U qs < score T qs ∧ score U qs.dedup < score T qs.dedup :=
  SparseQuest.streamRecovery V r X T Y qs inV enough binary contained valid run terminal
end

section
open SparseQuest
theorem transcriptCount {α β γ : Type*} [DecidableEq β]
    (C : Finset γ) (answer : γ → α → β)
    (two : ∀ q, (C.image fun t => answer t q).card ≤ 2)
    (probe : List β → α) (j : ℕ) :
    (C.image fun t => transcript probe (answer t) j).card ≤ 2 ^ j :=
  SparseQuest.transcriptCount C answer two probe j
end

section
open SparseQuest
theorem deterministicLower {α β γ : Type*} [DecidableEq β]
    (C : Finset γ) (answer : γ → α → β)
    (two : ∀ q, (C.image fun t => answer t q).card ≤ 2)
    (k j : ℕ) (size : C.card = 2 ^ k)
    (probe : List β → α) (guess : List β → γ)
    (success : ∀ t ∈ C, guess (transcript probe (answer t) j) = t) : k ≤ j :=
  SparseQuest.deterministicLower C answer two k j size probe guess success
end

section
open SparseQuest
theorem randomizedLower {α β γ Ω : Type*} [DecidableEq β] [MeasurableSpace Ω]
    (C : Finset γ) (answer : γ → α → β)
    (two : ∀ q, (C.image fun t => answer t q).card ≤ 2)
    (k j : ℕ) (size : C.card = 2 ^ k)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (probe : Ω → List β → α) (guess : Ω → List β → γ)
    (events : ∀ t ∈ C, MeasurableSet {ω | guess ω (transcript (probe ω) (answer t) j) = t}) :
    ∃ t ∈ C, μ.real {ω | guess ω (transcript (probe ω) (answer t) j) = t} ≤
      (2 : ℝ) ^ j / 2 ^ k :=
  SparseQuest.randomizedLower C answer two k j size μ probe guess events
end

section
open SparseQuest
theorem gadget (k : ℕ) :
    let V : Finset (GadgetTaxon k) := Finset.univ
    let r : GadgetTaxon k := Sum.inl 0
    V.card = 3 * k + 3 ∧
    ∃ (X : Finset (Split (GadgetTaxon k))) (C : Finset (Finset (Split (GadgetTaxon k))))
      (answer : Finset (Split (GadgetTaxon k)) → GadgetQuery k → Resolution (GadgetTaxon k)),
      X.card = V.card - 3 + k ∧ (∀ A ∈ X, ValidSplit V r A) ∧ C.card = 2 ^ k ∧
      (∀ T, T ∈ C ↔ BinarySystem V r T ∧ T ⊆ X) ∧
      (∀ T ∈ C, ∀ q : GadgetQuery k, Displays T (q.val, answer T q)) ∧
      (∀ q, (C.image fun T => answer T q).card ≤ 2) :=
  SparseQuest.gadget k
end

section
open SparseQuest
theorem transversalGap {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T U : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (treeT : BinarySystem V r T) (treeU : BinarySystem V r U)
    (admitT : T ⊆ X) (admitU : U ⊆ X) (diff : U ≠ T)
    (S : Finset (Finset α)) (d e z : ℕ)
    (witnesses : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      d ≤ (S.filter (fun q => Witnesses q A B)).card)
    (qs : List (Query α)) (distinct : (qs.map Prod.fst).Nodup)
    (observed : ∀ o ∈ qs, o.1 ∈ S)
    (wrong : (qs.filter (fun o => decide
      (¬ (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty))).length ≤ e)
    (omitted : S.card - qs.length ≤ z) :
    score U qs + d ≤ score T qs + 2 * e + z :=
  SparseQuest.transversalGap V r X T U inV enough treeT treeU admitT admitU diff S d e z witnesses qs distinct observed wrong omitted
end

section
open SparseQuest
theorem transversalMargin {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T U : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (treeT : BinarySystem V r T) (treeU : BinarySystem V r U)
    (admitT : T ⊆ X) (admitU : U ⊆ X) (diff : U ≠ T)
    (S : Finset (Finset α)) (d e z : ℕ)
    (supports : ∀ q ∈ S, q.card = 4 ∧ q ⊆ V)
    (witnesses : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      d ≤ (S.filter (fun q => Witnesses q A B)).card)
    (qs : List (Query α)) (distinct : (qs.map Prod.fst).Nodup)
    (observed : ∀ o ∈ qs, o.1 ∈ S)
    (wrong : (qs.filter (fun o => decide
      (¬ (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty))).length ≤ e)
    (omitted : S.card - qs.length ≤ z) (margin : 2 * e + z < d) :
    score U qs < score T qs :=
  SparseQuest.transversalMargin V r X T U inV enough treeT treeU admitT admitU diff S d e z supports witnesses qs distinct observed wrong omitted margin
end

section
open SparseQuest
theorem activeBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    let K := X.filter fun A => ∀ T ∈ F, A ∈ T
    let U := F.biUnion id
    K.card + U.card ≥ 2 * (V.card - 3) ∧ (U \ K).card ≤ 2 * (X.card - (V.card - 3)) :=
  SparseQuest.activeBound V r X F inV enough nonempty feasible
end

section
open SparseQuest
theorem posteriorMembership {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (F : Finset (Finset (Split α))) (inV : r ∈ V)
    (binary : ∀ T ∈ F, BinarySystem V r T) (qs : List (Query α))
    (valid : ∀ o ∈ qs, o.1 ⊆ V ∧ o.1.card = 4) (T : Finset (Split α)) :
    T ∈ survivors F qs ↔ T ∈ F ∧ T ⊆ (survivors F qs).biUnion id :=
  SparseQuest.posteriorMembership V r F inV binary qs valid T
end

section
open SparseQuest
theorem posteriorBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    ∃ P : Finset (Finset (Finset (Split α))),
      (∀ G, G ∈ P ↔ G.Nonempty ∧ ∃ qs : List (Query α),
        (∀ o ∈ qs, o.1 ⊆ V ∧ o.1.card = 4) ∧ G = survivors F qs) ∧
      P.card ≤ 4 ^ (X.card - (V.card - 3)) :=
  SparseQuest.posteriorBound V r X F inV enough nonempty feasible
end

section
open SparseQuest
theorem feasibleBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    F.card ≤ 2 ^ (X.card - (V.card - 3)) :=
  SparseQuest.feasibleBound V r X F inV enough nonempty feasible
end

section
open SparseQuest
theorem ternaryBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    ∃ P : Finset (Finset (Finset (Split α))),
      (∀ G, G ∈ P ↔ G.Nonempty ∧ ∃ qs : List (Query α),
        (∀ o ∈ qs, o.1 ⊆ V ∧ o.1.card = 4) ∧ G = survivors F qs) ∧
      P.card ≤ 3 ^ (X.card - (V.card - 3)) :=
  SparseQuest.ternaryBound V r X F inV enough nonempty feasible
end

section
open SparseQuest
theorem depthZero {H Q B : Type*} (label : H → Q → B) (S : Finset H) (ne : S.Nonempty) :
    Solvable label S 0 ↔ S.card ≤ 1 :=
  SparseQuest.depthZero label S ne
end

section
open SparseQuest
theorem minimaxStep {H Q B : Type*} [DecidableEq B] (label : H → Q → B) (S : Finset H)
    (ne : S.Nonempty) (d : ℕ) :
    Solvable label S (d + 1) ↔ S.card ≤ 1 ∨
      ∃ q : Q, ∀ b : B, (cell label S q b).Nonempty → Solvable label (cell label S q b) d :=
  SparseQuest.minimaxStep label S ne d
end

section
open SparseQuest
theorem informativeRoot {H Q B : Type*} [DecidableEq B] (label : H → Q → B) (S : Finset H)
    (ne : S.Nonempty) (d : ℕ) (depth : Solvable label S (d + 1))
    (least : ¬ Solvable label S d) :
    ∃ q : Q, ∀ b : B, (cell label S q b).Nonempty →
      (cell label S q b).card < S.card ∧ Solvable label (cell label S q b) d :=
  SparseQuest.informativeRoot label S ne d depth least
end

section
open SparseQuest
theorem firstError {α β Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (probe : List β → α)
    (trueAnswer : α → β) (estimate : Ω → α → β) (L : ℕ) (η : ENNReal)
    (pointwise : ∀ i < L, let q := probe (transcript probe trueAnswer i)
      μ {ω | estimate ω q ≠ trueAnswer q} ≤ η) :
    μ {ω | transcript probe (estimate ω) L ≠ transcript probe trueAnswer L} ≤
      (L : ENNReal) * η :=
  SparseQuest.firstError μ probe trueAnswer estimate L η pointwise
end

section
open SparseQuest
theorem confidenceContains {β : Type*} (f fh : β → ℝ)
    (truth bestObserved : β) (s : ℝ)
    (best : ∀ u, f truth ≤ f u) (bound : ∀ u, |fh u - f u| ≤ s) :
    fh truth ≤ fh bestObserved + 2 * s :=
  SparseQuest.confidenceContains f fh truth bestObserved s best bound
end

section
open SparseQuest
theorem confidenceSingleton {β : Type*} (f fh : β → ℝ)
    (truth bestObserved : β) (s : ℝ)
    (gap : ∀ u, u ≠ truth → f truth + 4 * s < f u)
    (observed : ∀ u, fh bestObserved ≤ fh u)
    (bound : ∀ u, |fh u - f u| ≤ s) :
    {u | fh u ≤ fh bestObserved + 2 * s} = {truth} :=
  SparseQuest.confidenceSingleton f fh truth bestObserved s gap observed bound
end

section
open SparseQuest
theorem scoreLipschitz {P F : Type*} [PseudoMetricSpace P] [PseudoMetricSpace F]
    (flatten : P → F) (iso : Isometry flatten) (rankSet : Set F) (x y : P) :
    |Metric.infDist (flatten x) rankSet - Metric.infDist (flatten y) rankSet| ≤ dist x y :=
  SparseQuest.scoreLipschitz flatten iso rankSet x y
end

section
open SparseQuest
theorem weightedHoeffding {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (w : ι → ℝ)
    (indep : iIndepFun X μ) (meas : ∀ i, AEMeasurable (X i) μ)
    (bounds : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1) (s : ℝ) (hs : 0 ≤ s) :
    μ.real {ω | s ≤ |∑ i, w i * (X i ω - ∫ z, X i z ∂μ)|} ≤
      2 * Real.exp (-2 * s^2 / (∑ i, w i ^ 2)) :=
  SparseQuest.weightedHoeffding μ X w indep meas bounds s hs
end

section
open SparseQuest
theorem patternTail {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin 256 → ι → Ω → ℝ) (w : ι → ℝ)
    (indep : ∀ j, iIndepFun (X j) μ) (meas : ∀ j i, AEMeasurable (X j i) μ)
    (bounds : ∀ j i, ∀ᵐ ω ∂μ, X j i ω ∈ Set.Icc 0 1)
    (p : EuclideanSpace ℝ (Fin 256)) (ph : Ω → EuclideanSpace ℝ (Fin 256))
    (mean : ∀ j, p j = ∑ i, w i * ∫ z, X j i z ∂μ)
    (emp : ∀ ω j, ph ω j = ∑ i, w i * X j i ω)
    (s : ℝ) (hs : 0 < s) :
    μ.real {ω | s ≤ dist (ph ω) p} ≤
      512 * Real.exp (-2 * s^2 / (256 * ∑ i, w i ^ 2)) :=
  SparseQuest.patternTail μ X w indep meas bounds p ph mean emp s hs
end

section
open SparseQuest
theorem sitePath {α β ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (probe : List β → α) (trueAnswer : α → β) (estimate : Ω → α → β) (L : ℕ)
    (X : α → Fin 256 → ι → Ω → ℝ) (w : ι → ℝ)
    (indep : ∀ q j, iIndepFun (X q j) μ)
    (meas : ∀ q j i, AEMeasurable (X q j i) μ)
    (bounds : ∀ q j i, ∀ᵐ ω ∂μ, X q j i ω ∈ Set.Icc 0 1)
    (p : α → EuclideanSpace ℝ (Fin 256)) (ph : α → Ω → EuclideanSpace ℝ (Fin 256))
    (mean : ∀ q j, p q j = ∑ i, w i * ∫ z, X q j i z ∂μ)
    (emp : ∀ q ω j, ph q ω j = ∑ i, w i * X q j i ω)
    (f : α → β → EuclideanSpace ℝ (Fin 256) → ℝ)
    (lip : ∀ q u x y, |f q u x - f q u y| ≤ dist x y)
    (best : ∀ ω q u, f q (estimate ω q) (ph q ω) ≤ f q u (ph q ω))
    (γ : ℝ) (hg : 0 < γ)
    (gap : ∀ i < L, let q := probe (transcript probe trueAnswer i)
      ∀ u, u ≠ trueAnswer q → f q (trueAnswer q) (p q) + γ ≤ f q u (p q)) :
    μ.real {ω | transcript probe (estimate ω) L ≠ transcript probe trueAnswer L} ≤
      (512 * L : ℝ) * Real.exp (-γ^2 / (512 * ∑ i, w i ^ 2)) :=
  SparseQuest.sitePath μ probe trueAnswer estimate L X w indep meas bounds p ph mean emp f lip best γ hg gap
end

section
open SparseQuest
theorem filterEquivalent {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T X : Finset (Split α)) (inV : r ∈ V) (tree : BinarySystem V r T)
    (q : Finset α) (sub : q ⊆ V) (four : q.card = 4) (possible : Finset (Resolution α)) :
    T ⊆ updateSets X q possible ↔ T ⊆ X ∧ ∃ u ∈ possible, Displays T (q, u) :=
  SparseQuest.filterEquivalent V r T X inV tree q sub four possible
end

section
open SparseQuest
theorem mandatoryCertified {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (T X : Finset (Split α)) (inV : r ∈ V) (tree : BinarySystem V r T)
    (subT : T ⊆ X) (S : Finset (Finset α)) (possible : Finset α → Finset (Resolution α))
    (valid : ∀ q ∈ S, q ⊆ V ∧ q.card = 4)
    (covers : ∀ q ∈ S, ∃ u ∈ possible q, Displays T (q, u)) (A : Split α)
    (mandatory : ∀ U, BinarySystem V r U → U ⊆ X →
      (∀ q ∈ S, U ⊆ updateSets X q (possible q)) → A ∈ U) :
    A ∈ T :=
  SparseQuest.mandatoryCertified V r T X inV tree subT S possible valid covers A mandatory
end

section
open SparseQuest
theorem manyWitnesses {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (A B : Split α) (inV : r ∈ V)
    (validA : ValidSplit V r A) (validB : ValidSplit V r B)
    (cross : Conflict A B) :
    V.card - 3 ≤ ((V.powersetCard 4).filter fun q => Witnesses q A B).card :=
  SparseQuest.manyWitnesses V r A B inV validA validB cross
end

section
open SparseQuest
theorem faultProgress {α : Type*} [DecidableEq α]
    (X : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (rich : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      2*e+z+1 ≤ (S.filter fun q => Witnesses q A B).card)
    (h : List (Reply α)) (erased : h.length - (labels h).length ≤ z)
    (conflict : ¬ CompatibleSet (live X e h)) :
    ∃ q, available X S e h q :=
  SparseQuest.faultProgress X S e z rich h erased conflict
end

section
open SparseQuest
theorem faultBudget {α : Type*} [DecidableEq α]
    (X T : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (ct : CompatibleSet T) (sub : T ⊆ X)
    (h : List (Reply α)) (run : FaultTrace X S e h)
    (wrong : (labels h).length - score T (labels h) ≤ e)
    (erased : h.length - (labels h).length ≤ z) :
    (h.map Prod.fst).Nodup ∧
    h.length ≤ (X.card - T.card)*(e+1) + e + z :=
  SparseQuest.faultBudget X T S e z ct sub h run wrong erased
end

section
open SparseQuest
theorem faultRecovery {α : Type*} [DecidableEq α]
    (V : Finset α) (r : α) (X T : Finset (Split α)) (e : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (tree : BinarySystem V r T) (sub : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) (h : List (Reply α))
    (wrong : (labels h).length - score T (labels h) ≤ e)
    (done : CompatibleSet (live X e h)) :
    live X e h = T ∧
      ∀ U : Finset (Split α), BinarySystem V r U → U ⊆ X → U ≠ T →
        score U (labels h) < score T (labels h) :=
  SparseQuest.faultRecovery V r X T e inV enough tree sub valid h wrong done
end

section
open SparseQuest
theorem faultPlan {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (valid : ∀ A ∈ X, ValidSplit V r A)
    (rich : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      2*e+z+1 ≤ (S.filter fun q => Witnesses q A B).card)
    (label : Finset (Split α) → ↥S → Resolution α)
    (truth : ∀ T, BinarySystem V r T → T ⊆ X → ∀ q : ↥S, Displays T (q.val,label T q)) :
    ∃ p : Plan (Finset (Split α)) ↥S (Option (Resolution α)),
      p.fresh univ ∧ p.budget ((X.card - (V.card-3))*(e+1) + e + z) ∧
      ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z :=
  SparseQuest.faultPlan V r X S e z inV enough valid rich label truth
end

section
open SparseQuest
theorem fixedFaultPlan {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (S : Finset (Finset α)) (e z : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (valid : ∀ A ∈ X, ValidSplit V r A)
    (rich : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      2*e+z+1 ≤ (S.filter fun q => Witnesses q A B).card)
    (label : Finset (Split α) → ↥S → Resolution α)
    (truth : ∀ T, BinarySystem V r T → T ⊆ X → ∀ q : ↥S, Displays T (q.val,label T q)) :
    ∃ (qs : List ↥S) (p : Plan (Finset (Split α)) ↥S (Option (Resolution α))),
      qs.Nodup ∧ qs.length = S.card ∧ p.fixed qs ∧
      ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z :=
  SparseQuest.fixedFaultPlan V r X S e z inV enough valid rich label truth
end

section
open SparseQuest
theorem universalFaultPlan {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (e z : ℕ)
    (inV : r ∈ V) (enough : 4 ≤ V.card) (valid : ∀ A ∈ X, ValidSplit V r A)
    (room : 2*e + z + 1 ≤ V.card - 3) :
    let S := V.powersetCard 4
    ∃ (label : Finset (Split α) → ↥S → Resolution α)
      (p : Plan (Finset (Split α)) ↥S (Option (Resolution α))),
      (∀ T, BinarySystem V r T → T ⊆ X → ∀ q : ↥S, Displays T (q.val,label T q)) ∧
      p.fresh univ ∧ p.budget ((X.card - (V.card-3))*(e+1) + e + z) ∧
      ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z :=
  SparseQuest.universalFaultPlan V r X e z inV enough valid room
end

section
open SparseQuest
theorem adaptiveFaultLower {H Q B : Type*} (label : H → Q → B)
    (k e z d : ℕ) (hk : 0 < k) (base : H) (alt : Fin k → H)
    (diff : ∀ i, alt i ≠ base)
    (one : ∀ i j q, label (alt i) q ≠ label base q → label (alt j) q ≠ label base q → i = j)
    (p : Plan H Q (Option B)) (bd : p.budget d) (h : p.resilient label base e z)
    (other : ∀ i, p.resilient label (alt i) e z) :
    k*(e+1)+e+z ≤ d :=
  SparseQuest.adaptiveFaultLower label k e z d hk base alt diff one p bd h other
end

section
open SparseQuest
theorem fixedFaultLower {H Q B : Type*} [DecidableEq B] (label : H → Q → B)
    (k e z : ℕ) (base : H) (alt : Fin k → H) (diff : ∀ i, alt i ≠ base)
    (one : ∀ i j q, label (alt i) q ≠ label base q → label (alt j) q ≠ label base q → i = j)
    (qs : List Q) (p : Plan H Q (Option B)) (fixed : p.fixed qs)
    (h : p.resilient label base e z) (other : ∀ i, p.resilient label (alt i) e z) :
    k*(2*e+z+1) ≤ qs.length :=
  SparseQuest.fixedFaultLower label k e z base alt diff one qs p fixed h other
end

section
open SparseQuest
theorem sharedTable {Q B : Type*} [DecidableEq Q] [DecidableEq B]
    (S : Finset Q) (base alt : Q → B) (e z : ℕ)
    (close : (S.filter (fun q => alt q ≠ base q)).card ≤ 2*e+z) :
    ∃ Z ⊆ S, Z.card ≤ z ∧ ∃ reply : Q → B,
      ((S \ Z).filter (fun q => reply q ≠ base q)).card ≤ e ∧
      ((S \ Z).filter (fun q => reply q ≠ alt q)).card ≤ e :=
  SparseQuest.sharedTable S base alt e z close
end

section
open SparseQuest
theorem adaptiveDistance {H Q B : Type*} [DecidableEq Q] [DecidableEq B]
    (label : H → Q → B) (f g : H) (diff : g ≠ f)
    (e z : ℕ) (p : Plan H Q (Option B)) (S : Finset Q) (fresh : p.fresh S)
    (h : p.resilient label f e z) (other : p.resilient label g e z) :
    2*e+z+1 ≤ (S.filter (fun q => label g q ≠ label f q)).card :=
  SparseQuest.adaptiveDistance label f g diff e z p S fresh h other
end

section
open SparseQuest
theorem faultGadget (k d : ℕ) (hd : d ≤ 3*k) :
    let V : Finset (GadgetTaxon k) := Finset.univ
    let r : GadgetTaxon k := Sum.inl 0
    V.card = 3*k+3 ∧
    ∃ (X base : Finset (Split (GadgetTaxon k)))
      (alt : Fin k → Finset (Split (GadgetTaxon k)))
      (label : Finset (Split (GadgetTaxon k)) → GadgetQuery k → Resolution (GadgetTaxon k))
      (S : Finset (Finset (GadgetTaxon k))),
      X.card = V.card - 3 + k ∧ (∀ A ∈ X, ValidSplit V r A) ∧
      BinarySystem V r base ∧ base ⊆ X ∧
      (∀ i, BinarySystem V r (alt i) ∧ alt i ⊆ X ∧ alt i ≠ base) ∧
      (∀ T, BinarySystem V r T → T ⊆ X → ∀ q : GadgetQuery k, Displays T (q.val,label T q)) ∧
      (∀ i j q, label (alt i) q ≠ label base q → label (alt j) q ≠ label base q → i = j) ∧
      (∀ i, (univ.filter (fun q => label (alt i) q ≠ label base q)).card ≤ 3*k) ∧
      S.card ≤ k*d ∧ (∀ q ∈ S, q.card = 4 ∧ q ⊆ V) ∧
      (∀ A ∈ X, ∀ B ∈ X, Conflict A B → d ≤ (S.filter fun q => Witnesses q A B).card) :=
  SparseQuest.faultGadget k d hd
end

section
open SparseQuest
theorem sharpFaultPlans (k e z : ℕ) (hk : 0 < k) :
    let V : Finset (GadgetTaxon k) := Finset.univ
    let r : GadgetTaxon k := Sum.inl 0
    V.card = 3*k+3 ∧
    ∃ (X : Finset (Split (GadgetTaxon k)))
      (label : Finset (Split (GadgetTaxon k)) → GadgetQuery k → Resolution (GadgetTaxon k)),
      X.card = V.card - 3 + k ∧ (∀ A ∈ X, ValidSplit V r A) ∧
      (∃ T, BinarySystem V r T ∧ T ⊆ X) ∧
      (∀ T, BinarySystem V r T → T ⊆ X → ∀ q : GadgetQuery k, Displays T (q.val,label T q)) ∧
      let solves := fun p : Plan (Finset (Split (GadgetTaxon k))) (GadgetQuery k)
          (Option (Resolution (GadgetTaxon k))) =>
        ∀ T, BinarySystem V r T → T ⊆ X → p.resilient label T e z
      (∀ p, solves p →
        (∀ N, p.budget N → k*(e+1)+e+z ≤ N) ∧
        (∀ qs, p.fixed qs → k*(2*e+z+1) ≤ qs.length) ∧
        (p.fresh univ → 2*e+z+1 ≤ 3*k)) ∧
      (2*e+z+1 ≤ 3*k →
        (∃ p, solves p ∧ p.fresh univ ∧ p.budget (k*(e+1)+e+z)) ∧
        (∃ p qs, solves p ∧ p.fixed qs ∧ qs.Nodup ∧ qs.length = k*(2*e+z+1))) :=
  SparseQuest.sharpFaultPlans k e z hk
end

end SparseQuestChallenge
