module

public import CharacterAnchors.SearchDefs

@[expose] public section

open CharacterAnchors Finset

namespace CharacterAnchorsChallenge

theorem privateAtLeaf {n : ℕ} {N : Network n} {x : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : x ∈ N.observed) :
    support N i = {x} ↔ Leaf N x ∧ i ∈ N.origin x := by
  sorry

theorem pairsAnchor {n : ℕ} {N : Network n} {x a : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hh : Hybrid N x)
    (hne : x ≠ a) (hs : support N i = {x, a}) :
    ∃ u, i ∈ N.origin u ∧ Arc N u x ∧ NormalPath N u a := by
  sorry

theorem sampledAnchor {n : ℕ} {N : Network n} {x a : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hh : Hybrid N x)
    (hp : Parents N x ⊆ N.observed) (hne : x ≠ a) (hs : support N i = {x, a}) :
    Arc N a x := by
  sorry

theorem soleCarrierForces {n : ℕ} {N : Network n} {x p : Fin n}
    {Y : Finset (Fin n)} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hpool : ParentPool N x Y)
    (hc : SoleCarrier N x Y p i) :
    Arc N p x := by
  sorry

theorem twoSoleCarriers {n : ℕ} {N : Network n} {x p q : Fin n}
    {Y : Finset (Fin n)} {i j : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hpool : ParentPool N x Y)
    (hk : AtMostTwo N) (hne : p ≠ q)
    (hp : SoleCarrier N x Y p i) (hq : SoleCarrier N x Y q j) :
    Hybrid N x ∧ Parents N x = {p, q} := by
  sorry

theorem singleAttachment {n : ℕ} {B : Network n} {p : Fin n} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B)
    (hp : p ∈ B.observed) :
    CanAttach B G {p} ↔ (newOrigin B G).Nonempty ∧
      B.mutated p = G \ newOrigin B G := by
  sorry

theorem pairAttachment {n : ℕ} {B : Network n} {p q : Fin n} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B)
    (hp : p ∈ B.observed) (hq : q ∈ B.observed) (hne : p ≠ q) :
    CanAttach B G {p, q} ↔
      G \ newOrigin B G ⊆ B.mutated p ∪ B.mutated q ∧
      B.origin p ∪ B.origin q ⊆ G ∧ ¬ Anc B p q ∧ ¬ Anc B q p := by
  sorry

theorem hiddenParentAmbiguity :
    ∃ N₁ N₂ : Network 8, ∃ x p q u : Fin 8, ∃ i j : ℕ,
      SimpleHomoplasy N₁ ∧ SimpleHomoplasy N₂ ∧
      PositiveNormals N₁ ∧ PositiveNormals N₂ ∧
      AtMostTwo N₁ ∧ AtMostTwo N₂ ∧
      SeparatedParents N₁ ∧ SeparatedParents N₂ ∧
      ParentalLoss N₁ ∧ ParentalLoss N₂ ∧ Temporal N₁ ∧ Temporal N₂ ∧
      N₁.observed = N₂.observed ∧ u ∉ N₁.observed ∧
      (∀ v ∈ N₁.observed, N₁.mutated v = N₂.mutated v) ∧
      Leaf N₁ x ∧ Leaf N₂ x ∧
      support N₁ i = {x, p} ∧ support N₁ j = {x, q} ∧
      Parents N₁ x = {p, q} ∧ Parents N₂ x = {u, q} ∧ p ≠ u := by
  sorry

theorem observedOrigin {n : ℕ} {N : Network n} {v : Fin n} {i : ℕ}
    (h : SimpleHomoplasy N) :
    i ∈ N.origin v ↔ (support N i).Nonempty ∧ LastCommon N (support N i) v := by
  sorry

theorem originDifference {n : ℕ} {N : Network n} {v : Fin n} (h : SimpleHomoplasy N) :
    N.origin v = N.mutated v \ (Parents N v).biUnion N.mutated := by
  sorry

theorem observedGenome {n : ℕ} {N : Network n} {v : Fin n} {i : ℕ}
    (h : SimpleHomoplasy N) :
    i ∈ N.mutated v ↔ ∃ u, LastCommon N (support N i) u ∧ Anc N u v ∧
      ∃ a ∈ support N i, NormalPath N v a := by
  sorry

theorem privateSet {n : ℕ} {N : Network n} {x : Fin n}
    (h : SimpleHomoplasy N) (hl : Leaf N x) : privateSites N x = N.origin x := by
  sorry

theorem differentAnchors {n : ℕ} {N : Network n} {x p q : Fin n} {i j : ℕ}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (hh : Hybrid N x)
    (xp : x ≠ p) (xq : x ≠ q) (pq : p ≠ q)
    (pi : support N i = {x,p}) (qj : support N j = {x,q}) :
    ∃ u v, u ≠ v ∧ Arc N u x ∧ Arc N v x ∧ NormalPath N u p ∧ NormalPath N v q ∧
      i ∈ N.origin u ∧ j ∈ N.origin v := by
  sorry

theorem normalLeafData {n : ℕ} {N : Network n} {x p : Fin n}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (hn : Normal N x) (px : Arc N p x) :
    N.mutated p = inherited N x := by
  sorry

theorem hybridCoverage {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (e : Parents N x = {p,q}) :
    inherited N x ⊆ N.mutated p ∪ N.mutated q := by
  sorry

theorem completeCandidates {n : ℕ} {N : Network n} {x : Fin n} {Y : Finset (Fin n)}
    (h : SimpleHomoplasy N) (hl : Leaf N x) (hne : x ≠ N.root)
    (hk : AtMostTwo N) (hpos : PositiveNormals N) (pool : ParentPool N x Y) :
    (∃ p ∈ Y, normalCandidate N x p ∧ Parents N x = {p}) ∨
    ∃ p ∈ Y, ∃ q ∈ Y, pairCandidate N x p q ∧ Parents N x = {p,q} := by
  sorry

theorem crossingCharacterization {n : ℕ} {N : Network n} (h : SimpleHomoplasy N)
    (pos : PositiveNormals N) :
    (∃ x, Hybrid N x) ↔ ∃ i j, Cross (support N i) (support N j) := by
  sorry

theorem isolatedRecognition {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N)
    (iso : Isolated N x p q) (cross : ∃ i j, Cross (support N i) (support N j))
    (emptyX : privateSites N x = ∅) (emptyP : privateSites N p = ∅)
    (emptyQ : privateSites N q = ∅) (pq : p ≠ q) :
    Hybrid N x ∧ Parents N x = {p,q} ∧ Children N p = {x} ∧ Children N q = {x} := by
  sorry

theorem separationActive {n : ℕ} {N : Network n} (g : GraphAxioms N)
    (pos : PositiveNormals N) (sep : SeparatedParents N) : ActiveParents N := by
  sorry

theorem orientPair {n : ℕ} {N : Network n} {x p : Fin n} {i : ℕ}
    (h : SimpleHomoplasy N) (pos : PositiveNormals N) (act : ActiveParents N)
    (hs : support N i = {x,p}) (sub : N.mutated p ⊂ N.mutated x) :
    i ∈ N.origin p := by
  sorry

theorem recognizeFork {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N)
    (act : ActiveParents N) (f : LabeledFork N x p q) : TerminalFork N x p q := by
  sorry

theorem fullTransmissionIff {n : ℕ} {N : Network n} {x p q : Fin n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N)
    (act : ActiveParents N) :
    LabeledFork N x p q ↔ TerminalFork N x p q ∧
      N.mutated p ∪ N.mutated q ⊆ N.mutated x := by
  sorry

theorem hybridParentExample :
    ∃ N : Network 6, ∃ x p q : Fin 6, SimpleHomoplasy N ∧
      PositiveNormals N ∧ AtMostTwo N ∧ ActiveParents N ∧
      LabeledFork N x p q ∧ TerminalFork N x p q ∧
      Hybrid N p ∧ ¬ SeparatedParents N ∧ ¬ ParentalLoss N := by
  sorry

theorem activityAmbiguity :
    ∃ A : Network 8, ∃ B : Network 9, ∃ x p q : Fin 8,
      SimpleHomoplasy A ∧ SimpleHomoplasy B ∧ PositiveNormals A ∧ PositiveNormals B ∧
      AtMostTwo A ∧ AtMostTwo B ∧
      B.observed = A.observed.image Fin.castSucc ∧
      (∀ v ∈ A.observed, B.mutated v.castSucc = A.mutated v) ∧
      ActiveParents A ∧ ¬ ActiveParents B ∧
      LabeledFork A x p q ∧ LabeledFork B x.castSucc p.castSucc q.castSucc ∧
      TerminalFork A x p q ∧ Normal B x.castSucc ∧ ¬ Leaf B x.castSucc := by
  sorry

theorem internalExample :
    ∃ N : Network 6, ∃ x p q : Fin 6, SimpleHomoplasy N ∧ AtMostTwo N ∧ PositiveNormals N ∧
      Isolated N x p q ∧ (∃ i j, Cross (support N i) (support N j)) ∧
      (∀ y ∈ N.observed, privateSites N y = ∅) ∧ p ≠ q ∧ Hybrid N x ∧
      Parents N x = {p,q} ∧ ¬ Leaf N x := by
  sorry

theorem attachmentCriterion {n : ℕ} {B : Network n} {P : Finset (Fin n)} {G : Genome}
    (hb : SimpleHomoplasy B) (hpos : PositiveNormals B) (hk : AtMostTwo B) :
    CanAttach B G P ↔ P.Nonempty ∧ P.card ≤ 2 ∧ Independent B P ∧
      (P.card ≤ 1 → (newOrigin B G).Nonempty ∧
        ∀ p ∈ P, B.mutated p = G \ newOrigin B G) ∧
      (2 ≤ P.card → G \ newOrigin B G ⊆ P.biUnion B.mutated ∧
        ∀ p ∈ P, B.origin p ⊆ G) := by
  sorry

theorem vertexBounds {n : ℕ} {N : Network n}
    (h : SimpleHomoplasy N) (hk : AtMostTwo N) (pos : PositiveNormals N) :
    (univ.filter fun v => 2 ≤ (Parents N v).card).card ≤ N.observed.card - 3 ∧
    n ≤ N.observed.card + (N.observed.card - 2) + (N.observed.card - 3) ∧
    n ≤ 1 + (N.observed.card - 3) + (signatures N).card := by
  sorry

theorem attainedBounds :
    ∃ N : Network 7, SimpleHomoplasy N ∧ AtMostTwo N ∧ PositiveNormals N ∧
      N.observed.card = 4 ∧ (signatures N).card = 5 ∧
      (univ.filter fun v => 2 ≤ (Parents N v).card).card = 1 := by
  sorry

theorem uniqueDecoration {n : ℕ} {N T : Network n} (h : SimpleHomoplasy N)
    (root : T.root = N.root) (arcs : T.arcs = N.arcs) (obs : T.observed = N.observed)
    (sample : ∀ a ∈ N.observed, T.mutated a = N.mutated a) : decorate T = N := by
  sorry

theorem exactSearch {k : ℕ} (r : Fin k) (D : Table k) (property : Test k) :
    Search r D property ↔ ∃ n, ∃ N : Network n, ∃ l, Fits r D N l ∧ property n N l := by
  sorry

theorem exactRecognition {k : ℕ} (r x p q : Fin k) (D : Table k) :
    Certified r x p q D ↔
    (∃ n, ∃ N : Network n, ∃ l, Fits r D N l) ∧
    (∀ n, ∀ N : Network n, ∀ l, Fits r D N l →
      Hybrid N (l x) ∧ Parents N (l x) = {l p,l q}) := by
  sorry

end CharacterAnchorsChallenge
