module
public import Prepyramid.Main
public noncomputable section
namespace PrepyramidChallenge
open Prepyramid Filter Topology
open scoped BigOperators

theorem concreteFive : ordered five ∧ Planar five ∧ ¬ Upward five := by
  apply Prepyramid.concreteFive <;> assumption

theorem exactUpwardThreshold {n : ℕ} (h : n ≤ 4) (f : Family n) (hf : ordered f) :
    Upward f := by
  apply Prepyramid.exactUpwardThreshold <;> assumption

theorem fiveClassification (f : Family 5) (hf : ordered f) :
    (¬ Upward f ↔ obstruction f) ∧ Planar f := by
  apply Prepyramid.fiveClassification <;> assumption

theorem concreteSix : ordered six ∧ biclique six 3 3 ∧ ¬ Planar six := by
  apply Prepyramid.concreteSix <;> assumption

theorem ordinaryThreshold {n : ℕ} (h : n ≤ 5) (f : Family n) (hf : ordered f) :
    Planar f := by
  apply Prepyramid.ordinaryThreshold <;> assumption

theorem allBicliques (p q n : ℕ) (hp : 2 ≤ p) (hq : 3 ≤ q) (hn : 2*p+q-3 ≤ n) :
    ∃ f : Family n, ordered f ∧ biclique f p q := by
  apply Prepyramid.allBicliques <;> assumption

theorem upperWidth (n : ℕ) (f : Family n) (hf : ordered f) : PathWidthLE f n := by
  apply Prepyramid.upperWidth <;> assumption

theorem lowerWidth {n : ℕ} (h : 6 ≤ n) :
    ∃ f : Family n, ordered f ∧ ¬ TreeWidthLE f ((n+3)/3-1) := by
  apply Prepyramid.lowerWidth <;> assumption
end PrepyramidChallenge
