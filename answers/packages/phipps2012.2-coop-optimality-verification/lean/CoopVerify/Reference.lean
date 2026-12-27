module

public import CoopVerify.Certificate

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

lemma available_sound {G : IntegralGraph} {x y w : ℕ} (h : edgeAvailable G x y w) :
    Link (realize G) x y w := by
  obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp h
  obtain ⟨rfl,k⟩ := of_decide_eq_true hmatch
  exact ⟨_, List.mem_map_of_mem he, rfl,k⟩

lemma walk_certificate_sound {G : IntegralGraph} {x y w : ℕ} {path : List (ℕ × ℕ)}
    (h : walkCertificate G x y w path) : PathWeight (realize G) x y w := by
  induction path generalizing x w with
  | nil =>
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
    rw [Nat.cast_zero]
    exact .nil x
  | cons step rest ih =>
    obtain ⟨z, edgeWeight⟩ := step
    simp only [walkCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hLink, hWeight⟩, hRest⟩ := h
    have hw := PathWeight.cons (available_sound hLink) (ih hRest)
    simpa only [← Nat.cast_add, Nat.add_sub_of_le hWeight] using hw

lemma walk_lower_bound {G : IntegralGraph} {values : List ℕ}
    (h : feasiblePotential G values) {x y : Vertex} {w : ℝ≥0}
    (walk : PathWeight (realize G) x y w) :
    (potential values y : ℝ≥0) ≤ potential values x + w := by
  induction walk with
  | nil => simp
  | @cons a b c wt wr hLink _ ih =>
    obtain ⟨e, he, rfl, hEnds⟩ := hLink
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    have hBoth := of_decide_eq_true (List.all_eq_true.mp h t ht)
    have hEdge : potential values b ≤ potential values a + t.weight := by
      rcases hEnds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hBoth.1
      · exact hBoth.2
    rw [← add_assoc]
    refine ih.trans (add_le_add_left ?_ wr)
    change _ ≤ _ + (t.weight : ℝ≥0)
    exact_mod_cast hEdge

lemma distance_certificate_sound {G : IntegralGraph} {values : List ℕ} {x y w : ℕ}
    {path : List (ℕ × ℕ)} (h : distanceCertificate G values x y w path) :
    IsDistance (realize G) x y w := by
  simp only [distanceCertificate, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hWalk, hPotential⟩, hZero, hTarget⟩ := h
  refine ⟨walk_certificate_sound hWalk, ?_⟩
  intro z walk
  simpa [hZero,hTarget] using walk_lower_bound hPotential walk

def modelPotentials : Fin 9 → List ℕ := ![
  [0, 14, 20, 32, 44, 44, 38, 30, 24, 6],
  [14, 0, 6, 18, 30, 30, 24, 22, 16, 20],
  [32, 18, 12, 0, 12, 34, 30, 40, 34, 38],
  [44, 30, 24, 12, 0, 22, 28, 50, 46, 50],
  [44, 30, 24, 34, 22, 0, 6, 28, 34, 50],
  [38, 24, 18, 30, 28, 6, 0, 22, 28, 44],
  [30, 22, 28, 40, 50, 28, 22, 0, 6, 24],
  [24, 16, 22, 34, 46, 34, 28, 6, 0, 18],
  [6, 20, 26, 38, 50, 50, 44, 24, 18, 0]]

def modelPaths : Fin 9 → List (List (ℕ × ℕ)) := ![
  [[], [(1, 14)], [(1, 14), (2, 6), (3, 12)], [(1, 14), (2, 6), (3, 12), (4, 12)], [(1, 14), (2, 6), (6, 18), (5, 6)], [(1, 14), (2, 6), (6, 18)], [(9, 6), (8, 18), (7, 6)], [(9, 6), (8, 18)], [(9, 6)]],
  [[(0, 14)], [], [(2, 6), (3, 12)], [(2, 6), (3, 12), (4, 12)], [(2, 6), (6, 18), (5, 6)], [(2, 6), (6, 18)], [(8, 16), (7, 6)], [(8, 16)], [(0, 14), (9, 6)]],
  [[(2, 12), (1, 6), (0, 14)], [(2, 12), (1, 6)], [], [(4, 12)], [(4, 12), (5, 22)], [(2, 12), (6, 18)], [(2, 12), (1, 6), (8, 16), (7, 6)], [(2, 12), (1, 6), (8, 16)], [(2, 12), (1, 6), (0, 14), (9, 6)]],
  [[(3, 12), (2, 12), (1, 6), (0, 14)], [(3, 12), (2, 12), (1, 6)], [(3, 12)], [], [(5, 22)], [(5, 22), (6, 6)], [(5, 22), (6, 6), (7, 22)], [(3, 12), (2, 12), (1, 6), (8, 16)], [(3, 12), (2, 12), (1, 6), (0, 14), (9, 6)]],
  [[(6, 6), (2, 18), (1, 6), (0, 14)], [(6, 6), (2, 18), (1, 6)], [(4, 22), (3, 12)], [(4, 22)], [], [(6, 6)], [(6, 6), (7, 22)], [(6, 6), (7, 22), (8, 6)], [(6, 6), (2, 18), (1, 6), (0, 14), (9, 6)]],
  [[(2, 18), (1, 6), (0, 14)], [(2, 18), (1, 6)], [(2, 18), (3, 12)], [(5, 6), (4, 22)], [(5, 6)], [], [(7, 22)], [(7, 22), (8, 6)], [(2, 18), (1, 6), (0, 14), (9, 6)]],
  [[(8, 6), (9, 18), (0, 6)], [(8, 6), (1, 16)], [(8, 6), (1, 16), (2, 6), (3, 12)], [(6, 22), (5, 6), (4, 22)], [(6, 22), (5, 6)], [(6, 22)], [], [(8, 6)], [(8, 6), (9, 18)]],
  [[(9, 18), (0, 6)], [(1, 16)], [(1, 16), (2, 6), (3, 12)], [(1, 16), (2, 6), (3, 12), (4, 12)], [(7, 6), (6, 22), (5, 6)], [(7, 6), (6, 22)], [(7, 6)], [], [(9, 18)]],
  [[(0, 6)], [(0, 6), (1, 14)], [(0, 6), (1, 14), (2, 6), (3, 12)], [(0, 6), (1, 14), (2, 6), (3, 12), (4, 12)], [(0, 6), (1, 14), (2, 6), (6, 18), (5, 6)], [(0, 6), (1, 14), (2, 6), (6, 18)], [(8, 18), (7, 6)], [(8, 18)], []]]


set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

lemma model_correct : realize model = reference := by rfl

lemma split_check : ∀ i j, data i j = splitMetric i j := by decide +kernel

lemma reference_check : ∀ i j, distanceCertificate model (modelPotentials i)
    (referenceTaxon i) (referenceTaxon j) (data i j) ((modelPaths i)[j.val]?.getD []) := by
  decide +kernel

lemma upper_check : reference.length + 1 = (vertices reference).card + 3 := by
  decide +kernel

lemma realizes_data (i j : Fin 9) :
    IsDistance reference (referenceTaxon i) (referenceTaxon j) (data i j) := by
  rw [← model_correct]
  exact distance_certificate_sound (reference_check i j)

end
end CoopVerify
