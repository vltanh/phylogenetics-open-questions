module

public import DenseLevelTwo.Main

@[expose] public section

namespace DenseLevelTwoChallenge
open DenseLevelTwo

/-- Lemma 2. The cyclic-order rule and the three-arm rule for four theta ports. -/
theorem thetaDisplay {A : Type*} [DecidableEq A]
    (arms : Fin 3 → List A)
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ arms i, x ∉ arms j)
    (hnodup : ∀ i, (arms i).Nodup) (a b c d : A)
    (hd : [a,b,c,d].Nodup)
    (hports : ∀ x ∈ [a,b,c,d], ∃ i, x ∈ arms i) :
    let q := pairing a b c d
    (threeArms arms q → thetaDisplays arms q) ∧
    (∀ i j : Fin 3, i ≠ j →
      (∀ x ∈ support q, x ∈ arms i ∨ x ∈ arms j) →
      (thetaDisplays arms q ↔ noncrossing (arms i ++ (arms j).reverse) q)) := by
  exact DenseLevelTwo.thetaDisplay arms hdisj hnodup a b c d hd hports

/-- Lemma 3. The six anchor leaves enter one theta in the three specified pairs. -/
theorem anchorForcing {n : ℕ} (N : Network (Taxon n))
    (hN : N.levelTwo) (hQ : N.displaysAll (anchors n)) :
    ∃ (T : N.Theta) (p : (Fin 3 × Bool) ↪ Fin N.vertexCount)
      (f : Equiv.Perm (Fin 3)),
      ∀ i, p (i, false) ∈ T.arm (f i) ∧ p (i, true) ∈ T.arm (f i) ∧
        N.enters T (p (i, false)) (left i) ∧ N.enters T (p (i, true)) (right i) := by
  exact DenseLevelTwo.anchorForcing N hN hQ

/-- Theorem 1, reduction and density. The explicit input transform is polynomial
by enumeration of four-sets and graph edges, as shown in the manuscript. -/
theorem denseReduction {n : ℕ} (G : SimpleGraph (Fin n)) :
    dense (reduce G) ∧
    (threeColorable G ↔ ∃ N : Network (Taxon n), N.levelTwo ∧ N.displaysAll (reduce G)) ∧
    (threeColorable G ↔
      ∃ N : Network (Taxon n), N.levelTwo ∧ N.simple ∧ N.displaysAll (reduce G)) := by
  exact DenseLevelTwo.denseReduction G

/-- Theorem 1, certificate bound for the general and simple witness classes. -/
theorem smallCertificate :
    ∃ C : ℕ, ∀ (n : ℕ) (Q : Set (Quartet (Fin n))) (simpleOnly : Bool), 4 ≤ n →
      (∃ N : Network (Fin n), N.levelTwo ∧ (simpleOnly = true → N.simple) ∧ N.displaysAll Q) →
      ∃ N : Network (Fin n), N.levelTwo ∧ (simpleOnly = true → N.simple) ∧ N.displaysAll Q ∧
        N.vertexCount + N.edgeCount ≤ C * n := by
  exact DenseLevelTwo.smallCertificate


/-- Section 4. The smaller anchor table still forces the three specified pairs. -/
theorem thinnedAnchorForcing {n : ℕ} (N : Network (Taxon n))
    (hN : N.levelTwo) (hQ : N.displaysAll (thinnedAnchorProfile n)) :
    ∃ (T : N.Theta) (p : (Fin 3 × Bool) ↪ Fin N.vertexCount)
      (f : Equiv.Perm (Fin 3)),
      ∀ i, p (i, false) ∈ T.arm (f i) ∧ p (i, true) ∈ T.arm (f i) ∧
        N.enters T (p (i, false)) (left i) ∧ N.enters T (p (i, true)) (right i) := by
  exact DenseLevelTwo.thinnedAnchorForcing N hN hQ

/-- Theorem 1 with at most two resolutions in each input cell. -/
theorem denseReductionTwo {n : ℕ} (G : SimpleGraph (Fin n)) :
    dense (reduceTwo G) ∧
    (∀ S : Finset (Taxon n), S.card = 4 → cellSize (reduceTwo G) S ≤ 2) ∧
    (threeColorable G ↔ ∃ N : Network (Taxon n), N.levelTwo ∧ N.displaysAll (reduceTwo G)) ∧
    (threeColorable G ↔
      ∃ N : Network (Taxon n), N.levelTwo ∧ N.simple ∧ N.displaysAll (reduceTwo G)) := by
  exact DenseLevelTwo.denseReductionTwo G

end DenseLevelTwoChallenge
