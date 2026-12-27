module
public import SparseQuest.Design
import SparseQuest.Total
import SparseQuest.Witness
import SparseQuest.Active

@[expose] public noncomputable section
namespace SparseQuest

theorem posteriorMembership {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (F : Finset (Finset (Split α))) (inV : r ∈ V)
    (binary : ∀ T ∈ F, BinarySystem V r T) (qs : List (Query α))
    (valid : ∀ o ∈ qs, o.1 ⊆ V ∧ o.1.card = 4) (T : Finset (Split α)) :
    T ∈ survivors F qs ↔ T ∈ F ∧ T ⊆ (survivors F qs).biUnion id := by
  classical
  constructor
  · intro ht
    exact ⟨(Finset.mem_filter.mp ht).1, fun A ha => Finset.mem_biUnion.mpr ⟨T, ht, ha⟩⟩
  · rintro ⟨ht, sub⟩
    apply Finset.mem_filter.mpr
    refine ⟨ht, ?_⟩
    intro o ho
    obtain ⟨u, A, ha, forced⟩ := totalResolution V r T inV (binary T ht)
      o.1 (valid o ho).1 (valid o ho).2
    obtain ⟨S, hs, as⟩ := Finset.mem_biUnion.mp (sub ha)
    obtain ⟨sf, agrees⟩ := Finset.mem_filter.mp hs
    obtain ⟨B, bs, displayed⟩ := agrees o ho
    have eq := compatible_restrictions A B o.1 u o.2
      ((binary S sf).2.1 A as B bs) forced displayed
    exact ⟨A, ha, forced.trans (congrArg some eq)⟩

theorem posteriorBound {α : Type*} [DecidableEq α] (V : Finset α) (r : α)
    (X : Finset (Split α)) (F : Finset (Finset (Split α)))
    (inV : r ∈ V) (enough : 4 ≤ V.card) (nonempty : F.Nonempty)
    (feasible : ∀ T ∈ F, BinarySystem V r T ∧ T ⊆ X) :
    ∃ P : Finset (Finset (Finset (Split α))),
      (∀ G, G ∈ P ↔ G.Nonempty ∧ ∃ qs : List (Query α),
        (∀ o ∈ qs, o.1 ⊆ V ∧ o.1.card = 4) ∧ G = survivors F qs) ∧
      P.card ≤ 4 ^ (X.card - (V.card - 3)) := by
  classical
  let K := X.filter fun A => ∀ T ∈ F, A ∈ T
  let U := F.biUnion id
  let P := F.powerset.filter fun G => G.Nonempty ∧ ∃ qs : List (Query α),
    (∀ o ∈ qs, o.1 ⊆ V ∧ o.1.card = 4) ∧ G = survivors F qs
  have sub (G : Finset (Finset (Split α))) (hg : G ∈ P) : G ⊆ F :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hg).1
  have code (G : Finset (Finset (Split α))) (hg : G ∈ P) (T : Finset (Split α)) :
      T ∈ G ↔ T ∈ F ∧ T ⊆ (G.biUnion id \ K) ∪ K := by
    have common : K ⊆ G.biUnion id := by
      intro A ha
      obtain ⟨S, hs⟩ := (Finset.mem_filter.mp hg).2.1
      exact Finset.mem_biUnion.mpr ⟨S, hs, (Finset.mem_filter.mp ha).2 S (sub G hg hs)⟩
    rw [Finset.sdiff_union_of_subset common]
    obtain ⟨qs, valid, eq⟩ := (Finset.mem_filter.mp hg).2.2
    rw [eq]
    exact posteriorMembership V r F inV (fun S hs => (feasible S hs).1) qs valid T
  refine ⟨P, ?_, ?_⟩
  · intro G
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨qs, _, eq⟩ := h.2
    rw [eq]
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have inject : P.card ≤ (U \ K).powerset.card := by
    apply Finset.card_le_card_of_injOn (fun G => G.biUnion id \ K)
    · intro G hg
      apply Finset.mem_powerset.mpr
      apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
      intro A ha
      obtain ⟨T, ht, mem⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_biUnion.mpr ⟨T, sub G hg ht, mem⟩
    · intro G hg H hh eq
      change G.biUnion id \ K = H.biUnion id \ K at eq
      ext T
      rw [code G hg T, code H hh T, eq]
  have active : (U \ K).card ≤ 2 * (X.card - (V.card - 3)) :=
    (activeBound V r X F inV enough nonempty feasible).2
  rw [Finset.card_powerset] at inject
  have upper := inject.trans (Nat.pow_le_pow_right (by decide) active)
  rw [pow_mul] at upper
  exact upper

end SparseQuest
