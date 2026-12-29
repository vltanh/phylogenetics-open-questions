import Mathlib

noncomputable section

/-!
Finite recognition certificates for common tree apartments.  The geometric use of
these certificates is in the paper.  All graph terms below are ordinary Mathlib
graphs: connectivity is not replaced by a numerical definition.
-/

namespace ApartmentGeodesics

open scoped BigOperators

theorem finite_sum_saturation {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℕ) (hle : ∀ i ∈ s, a i ≤ b i) :
    (∑ i ∈ s, a i) = (∑ i ∈ s, b i) ↔ ∀ i ∈ s, a i = b i := by
  revert hle
  induction s using Finset.induction_on with
  | empty => intro hle; simp
  | @insert j s hjs ih =>
      intro hle
      have hj : a j ≤ b j := hle j (Finset.mem_insert_self j s)
      have ht : ∀ i ∈ s, a i ≤ b i := fun i hi =>
        hle i (Finset.mem_insert_of_mem hi)
      have hs : (∑ i ∈ s, a i) ≤ (∑ i ∈ s, b i) :=
        Finset.sum_le_sum ht
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      constructor
      · intro h i hi
        have heqj : a j = b j := by omega
        have heqs : (∑ i ∈ s, a i) = (∑ i ∈ s, b i) := by omega
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact heqj
        · exact (ih ht).mp heqs i hi
      · intro h
        have heqj := h j (Finset.mem_insert_self j s)
        have heqs := (ih ht).mpr (fun i hi => h i (Finset.mem_insert_of_mem hi))
        omega

noncomputable def inducedEdgeCount {V : Type*} (G : SimpleGraph V)
    (C : Finset V) : ℕ :=
  (G.induce (↑C : Set V)).edgeSet.ncard

noncomputable def apartmentScore {V : Type*} (G : SimpleGraph V)
    (family : Finset (Finset V)) : ℕ :=
  ∑ C ∈ family, inducedEdgeCount G C

def apartmentCapacity {V : Type*} (family : Finset (Finset V)) : ℕ :=
  ∑ C ∈ family, (C.card - 1)

def SupportsClades {V : Type*} (G : SimpleGraph V)
    (family : Finset (Finset V)) : Prop :=
  ∀ C ∈ family, (G.induce (↑C : Set V)).Connected

theorem induced_forest_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (C : Finset V) (hC : C.Nonempty) :
    inducedEdgeCount G C ≤ C.card - 1 := by
  letI : Nonempty {v : V // v ∈ C} := ⟨⟨hC.choose, hC.choose_spec⟩⟩
  have h := (hG.induce (↑C : Set V)).ncard_edgeSet_add_one_le_card
  have h' : inducedEdgeCount G C + 1 ≤ C.card := by
    simpa [inducedEdgeCount, Nat.card_eq_fintype_card] using h
  omega

theorem induced_forest_saturated_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (C : Finset V) (hC : C.Nonempty) :
    inducedEdgeCount G C = C.card - 1 ↔
      (G.induce (↑C : Set V)).Connected := by
  have hcpos : 0 < C.card := Finset.card_pos.mpr hC
  constructor
  · intro h
    have he : (G.induce (↑C : Set V)).edgeSet.ncard + 1 =
        Nat.card {v : V // v ∈ C} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
      change inducedEdgeCount G C + 1 = C.card
      omega
    exact ((SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card).mpr
      ⟨hG.induce (↑C : Set V), he⟩).connected
  · intro h
    have ht : (G.induce (↑C : Set V)).IsTree := ⟨h, hG.induce (↑C : Set V)⟩
    have he : inducedEdgeCount G C + 1 = C.card := by
      simpa [inducedEdgeCount, Nat.card_eq_fintype_card] using ht.ncard_edgeSet_add_one
    omega

theorem apartment_score_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (family : Finset (Finset V))
    (hne : ∀ C ∈ family, C.Nonempty) :
    apartmentScore G family ≤ apartmentCapacity family := by
  exact Finset.sum_le_sum (fun C hC => induced_forest_bound G hG C (hne C hC))

theorem apartment_score_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (family : Finset (Finset V))
    (hne : ∀ C ∈ family, C.Nonempty) :
    apartmentScore G family = apartmentCapacity family ↔ SupportsClades G family := by
  rw [apartmentScore, apartmentCapacity,
    finite_sum_saturation family (inducedEdgeCount G) (fun C => C.card - 1)
      (fun C hC => induced_forest_bound G hG C (hne C hC))]
  constructor
  · intro h C hC
    exact (induced_forest_saturated_iff G hG C (hne C hC)).mp (h C hC)
  · intro h C hC
    exact (induced_forest_saturated_iff G hG C (hne C hC)).mpr (h C hC)

/-- Double counting gives the additive edge weights used by maximum spanning tree.
`incident e c` means that both endpoints of the edge `e` lie in clade `c`.
-/
theorem incidence_score_exchange {E C : Type*} [DecidableEq E] [DecidableEq C]
    (edges : Finset E) (clades : Finset C) (incident : E → C → Prop)
    [DecidableRel incident] :
    (∑ e ∈ edges, (clades.filter (incident e)).card) =
      ∑ c ∈ clades, (edges.filter (fun e => incident e c)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- A maximum-score tree is a complete YES/NO recognition certificate.
The maximizing tree may be found by the standard maximum-spanning-tree algorithm,
using `incidence_score_exchange`; its implementation is not hidden in this theorem.
-/
theorem maximum_tree_recognizes {V : Type*} [DecidableEq V]
    (family : Finset (Finset V)) (hne : ∀ C ∈ family, C.Nonempty)
    (G : SimpleGraph V) (hG : G.IsTree)
    (hmax : ∀ H : SimpleGraph V, H.IsTree →
      apartmentScore H family ≤ apartmentScore G family) :
    (∃ H : SimpleGraph V, H.IsTree ∧ SupportsClades H family) ↔
      apartmentScore G family = apartmentCapacity family := by
  constructor
  · rintro ⟨H, hH, hsup⟩
    have he := (apartment_score_iff H hH.isAcyclic family hne).mpr hsup
    have hlo := hmax H hH
    have hhi := apartment_score_bound G hG.isAcyclic family hne
    omega
  · intro he
    exact ⟨G, hG, (apartment_score_iff G hG.isAcyclic family hne).mp he⟩

/- Indexed clades retain repeated occurrences across different input trees.
This is the form used by the linear-depth table in the implementation. -/

noncomputable def indexedApartmentScore {V ι : Type*} (G : SimpleGraph V)
    (indices : Finset ι) (clade : ι → Finset V) : ℕ :=
  ∑ i ∈ indices, inducedEdgeCount G (clade i)

def indexedApartmentCapacity {V ι : Type*} (indices : Finset ι)
    (clade : ι → Finset V) : ℕ := ∑ i ∈ indices, ((clade i).card-1)

theorem indexed_apartment_score_bound {V ι : Type*} [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty) :
    indexedApartmentScore G indices clade ≤ indexedApartmentCapacity indices clade := by
  exact Finset.sum_le_sum fun i hi => induced_forest_bound G hG (clade i) (hne i hi)

theorem indexed_apartment_score_iff {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty) :
    indexedApartmentScore G indices clade = indexedApartmentCapacity indices clade ↔
      ∀ i ∈ indices, (G.induce (↑(clade i) : Set V)).Connected := by
  rw [indexedApartmentScore, indexedApartmentCapacity,
    finite_sum_saturation indices (fun i => inducedEdgeCount G (clade i))
      (fun i => (clade i).card-1)
      (fun i hi => induced_forest_bound G hG (clade i) (hne i hi))]
  constructor
  · intro h i hi
    exact (induced_forest_saturated_iff G hG (clade i) (hne i hi)).mp (h i hi)
  · intro h i hi
    exact (induced_forest_saturated_iff G hG (clade i) (hne i hi)).mpr (h i hi)

theorem indexed_maximum_tree_recognizes {V ι : Type*}
    [DecidableEq V] [DecidableEq ι] (indices : Finset ι)
    (clade : ι → Finset V) (hne : ∀ i ∈ indices, (clade i).Nonempty)
    (G : SimpleGraph V) (hG : G.IsTree)
    (hmax : ∀ H : SimpleGraph V, H.IsTree →
      indexedApartmentScore H indices clade ≤ indexedApartmentScore G indices clade) :
    (∃ H : SimpleGraph V, H.IsTree ∧
      ∀ i ∈ indices, (H.induce (↑(clade i) : Set V)).Connected) ↔
      indexedApartmentScore G indices clade = indexedApartmentCapacity indices clade := by
  constructor
  · rintro ⟨H, hH, hs⟩
    have he := (indexed_apartment_score_iff H hH.isAcyclic indices clade hne).mpr hs
    have hlo := hmax H hH
    have hhi := indexed_apartment_score_bound G hG.isAcyclic indices clade hne
    omega
  · intro he
    exact ⟨G, hG,
      (indexed_apartment_score_iff G hG.isAcyclic indices clade hne).mp he⟩

end ApartmentGeodesics

end
