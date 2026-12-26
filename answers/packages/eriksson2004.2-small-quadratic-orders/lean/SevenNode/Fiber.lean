module

public import SevenNode.FaceBounds

@[expose] public section

open scoped BigOperators

namespace SevenNode

private theorem face_code_order {k l j m : ℕ} (hk : k ≤ 9) (hl : l ≤ 9)
    (hj : j ≤ 2 * k) (hm : m ≤ 2 * l)
    (h : columnCode (faceGrade k j) ≤ columnCode (faceGrade l m)) : l ≤ k := by
  simp [columnCode, faceGrade, Fin.sum_univ_succ] at h
  omega

private theorem face_triples {k₁ k₂ k₃ j₁ j₂ j₃ : ℕ}
    (h₁₂ : k₂ ≤ k₁) (h₂₃ : k₃ ≤ k₂)
    (hk : k₁ + k₂ + k₃ = 6) (hj : j₁ + j₂ + j₃ = 9)
    (h₁ : j₁ ≤ upper k₁) (h₂ : j₂ ≤ upper k₂) (h₃ : j₃ ≤ upper k₃) :
    (k₁ = 6 ∧ k₂ = 0 ∧ k₃ = 0 ∧ j₁ = 9 ∧ j₂ = 0 ∧ j₃ = 0) ∨
    (k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2 ∧ j₁ = 3 ∧ j₂ = 3 ∧ j₃ = 3) := by
  have hs :
      (k₁ = 6 ∧ k₂ = 0 ∧ k₃ = 0) ∨ (k₁ = 5 ∧ k₂ = 1 ∧ k₃ = 0) ∨
      (k₁ = 4 ∧ k₂ = 2 ∧ k₃ = 0) ∨ (k₁ = 3 ∧ k₂ = 3 ∧ k₃ = 0) ∨
      (k₁ = 4 ∧ k₂ = 1 ∧ k₃ = 1) ∨ (k₁ = 3 ∧ k₂ = 2 ∧ k₃ = 1) ∨
      (k₁ = 2 ∧ k₂ = 2 ∧ k₃ = 2) := by omega
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num [upper] at h₁ h₂ h₃ ⊢ <;> omega

theorem larger_fiber :
    largerFiber = {(C, A, A), (B, B, B)} := by
  ext triple
  constructor
  · rcases triple with ⟨u, v, w⟩
    rintro ⟨⟨s, rfl⟩, ⟨t, rfl⟩, ⟨r, rfl⟩, hst, htr, hg⟩
    have hg₁ : largerColumn s 1 + largerColumn t 1 + largerColumn r 1 = 0 :=
      congrFun hg 1
    obtain ⟨ks, js, hks, hjs, hjs', hs⟩ := larger_face_bounds s (by omega)
    obtain ⟨kt, jt, hkt, hjt, hjt', ht⟩ := larger_face_bounds t (by omega)
    obtain ⟨kr, jr, hkr, hjr, hjr', hr⟩ := larger_face_bounds r (by omega)
    simp only [hs, ht, hr] at hst htr hg ⊢
    have hkt' := face_code_order hks hkt hjs' hjt' hst
    have hkr' := face_code_order hkt hkr hjt' hjr' htr
    have hg₀ : (18 - 2 * ks) + (18 - 2 * kt) + (18 - 2 * kr) = 42 := congrFun hg 0
    have hg₃ : js + jt + jr = 9 := congrFun hg 3
    rcases face_triples hkt' hkr' (by omega) hg₃ hjs hjt hjr with
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · intro h
    rcases h with rfl | rfl
    · exact binary_witness_fiber_members.1
    · exact binary_witness_fiber_members.2

theorem pair_degree_B {s t : LargerState} (h : largerColumn s + largerColumn t = B + B) :
    largerColumn s = B ∧ largerColumn t = B := by
  have hz : largerColumn s 1 + largerColumn t 1 = 0 := congrFun h 1
  obtain ⟨k, j, hk, hj, hj', hs⟩ := larger_face_bounds s (by omega)
  obtain ⟨l, i, hl, hi, hi', ht⟩ := larger_face_bounds t (by omega)
  rw [hs, ht] at h ⊢
  have hzero : 18 - 2 * k + (18 - 2 * l) = 28 := congrFun h 0
  have hthree : j + i = 6 := congrFun h 3
  have hcases : (k = 0 ∧ l = 4) ∨ (k = 1 ∧ l = 3) ∨ (k = 2 ∧ l = 2) ∨
      (k = 3 ∧ l = 1) ∨ (k = 4 ∧ l = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> norm_num [upper] at hj hi
  · omega
  · omega
  · obtain rfl : j = 3 := by omega
    obtain rfl : i = 3 := by omega
    decide
  · omega
  · omega

end SevenNode
