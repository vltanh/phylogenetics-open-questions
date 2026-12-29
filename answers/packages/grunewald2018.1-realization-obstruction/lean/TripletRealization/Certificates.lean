import TripletRealization.Core
import TripletRealization.GraphData

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TripletRealization

private theorem uniqueCover_iff {n : ℕ} (s : Finset (Triple n)) (a b : V n) :
    (∃! t, t ∈ s ∧ a ∈ vertices t ∧ b ∈ vertices t) ↔
      (s.filter (fun t => a ∈ vertices t ∧ b ∈ vertices t)).card = 1 := by
  simpa only [Finset.mem_filter] using
    (Finset.card_eq_one_iff_existsUnique
      (s := s.filter (fun t => a ∈ vertices t ∧ b ∈ vertices t))).symm

theorem graph8_simple : Simple graph8 := by decide

theorem graph8_triangles : triangles graph8 = triangles8 := by decide

theorem graph8_triangle_count : (triangles graph8).card = 4 := by
  rw [graph8_triangles]
  decide

theorem graph8_decomposition : TriangularDecomposition graph8 := by
  unfold TriangularDecomposition
  rw [graph8_triangles]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [triangles8, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
    fin_cases a <;> decide
  · simp_rw [uniqueCover_iff]
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  · simp only [triangles8, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    repeat' apply And.intro
    all_goals decide

theorem graph8_certificate : CertificateValid graph8 certificate8 := by decide

theorem graph8_twoConnected : TwoConnected graph8 :=
  certificate_twoConnected (by decide) graph8_simple graph8_certificate

theorem graph21_simple : Simple graph21 := by decide

theorem graph21_triangles : triangles graph21 = triangles21 := by decide

theorem graph21_triangle_count : (triangles graph21).card = 19 := by
  rw [graph21_triangles]
  decide

theorem graph21_decomposition : TriangularDecomposition graph21 := by
  unfold TriangularDecomposition
  rw [graph21_triangles]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [triangles21, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
    fin_cases a <;> decide
  · simp_rw [uniqueCover_iff]
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  · simp only [triangles21, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    repeat' apply And.intro
    all_goals decide

theorem graph21_certificate : CertificateValid graph21 certificate21 := by decide

theorem graph21_twoConnected : TwoConnected graph21 :=
  certificate_twoConnected (by decide) graph21_simple graph21_certificate

theorem obstruction21_subset : obstruction21 ⊆ triangles graph21 := by
  rw [graph21_triangles]
  decide

theorem obstruction21_nonempty : obstruction21.Nonempty := by decide

theorem obstruction21_counts : obstruction21.card = 15 ∧
    (unionVertices obstruction21).card = 15 := by decide

end TripletRealization
