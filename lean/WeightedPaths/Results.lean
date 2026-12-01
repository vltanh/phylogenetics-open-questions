module
public import WeightedPaths.Defs
public noncomputable section

namespace WeightedPaths

theorem three_port_forced {G : Graph 3} (hb : binary G) (hk : bounded G 2)
    (hxy : (routes G 0 1).card=3) (hxz : (routes G 0 2).card=4)
    (hyz : (routes G 1 2).card=4) : isomorphic G first.graph := by
  sorry

theorem two_positive_optima : optimal example first ∧ optimal example second ∧
    cost first=39 ∧ cost second=39 ∧ ¬weightedIso first second := by
  sorry

theorem exact_fibre {G : Weighted 3} (h : realizes G example) :
    weightedIso G first ∨ weightedIso G second := by
  sorry

theorem cherry_family {n : ℕ} (hn : 3≤n) :
    ∃ (D : Table n) (F H : Weighted n), optimal D F ∧ optimal D H ∧
      cost F=39+2*((n-3 : ℕ) : ℝ) ∧ ¬weightedIso F H ∧
      ∀ G, realizes G D → weightedIso G F ∨ weightedIso G H := by
  sorry

theorem strict_diamond_improvement {L d : ℝ} (hL : 0<L) (hd : 0<d) {F : Weighted 2}
    (hF : realizes F (diamondData L d)) :
    ∃ H, realizes H (diamondData L d) ∧ cost H<cost F := by
  sorry

theorem diamond_infimum {L d : ℝ} (hL : 0<L) (hd : 0<d) :
    (∀ F, realizes F (diamondData L d) → L+d<cost F) ∧
    ∀ ε : ℝ, 0<ε → ∃ F, realizes F (diamondData L d) ∧ cost F<L+d+ε := by
  sorry

theorem topology_bound {n P : ℕ} {G : Graph n} (hg : binary G) (hk : bounded G 2)
    (hp : ∀ i j, i<j → (routes G i j).card≤P) :
    G.verts.card≤(6*n-10)+4*(2*n-3)*Nat.log 4 P := by
  sorry

theorem face_support {m : ℕ} (S : Finset (Fin m → ℝ)) (hn : S.Nonempty)
    (hv : ∀ v ∈ S, ∀ i, 0≤v i) :
    (∀ i, ∃ v ∈ S, 0<v i) ↔
    ∃ w : (Fin m → ℝ) → ℝ, (∀ v ∈ S, 0≤w v) ∧
      (∑ v ∈ S, w v)=1 ∧ ∀ i, 0<∑ v ∈ S, w v*v i := by
  sorry

theorem unique_cube {v : WeightVector} (hv : nearCenter v uniqueCenter) :
    optimal (dataAt v) (theta v) ∧ ∀ F, realizes F (dataAt v) → weightedIso F (theta v) := by
  sorry

theorem multiple_cube {v : WeightVector} (hv : nearCenter v multipleCenter) :
    ∃ H : Weighted 3, optimal (dataAt v) (theta v) ∧ optimal (dataAt v) H ∧
      ¬weightedIso (theta v) H ∧ ∀ F, realizes F (dataAt v) → weightedIso F (theta v) ∨ weightedIso F H := by
  sorry

end WeightedPaths
