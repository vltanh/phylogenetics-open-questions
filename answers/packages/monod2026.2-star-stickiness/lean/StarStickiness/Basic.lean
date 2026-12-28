module

public import StarStickiness.Model

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {E I X : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X]

theorem pair_count (X : Type*) [Fintype X] [DecidableEq X] :
    Fintype.card (LeafPair X) = (Fintype.card X).choose 2 :=
  Fintype.card_finset_len 2

theorem inhabited_pairs (hn : 3 ≤ Fintype.card X) : Nonempty (LeafPair X) := by
  rw [← Fintype.card_pos_iff, pair_count]
  exact Nat.choose_pos (by omega)

omit [Fintype X] in
theorem pair_rep (e : LeafPair X) : ∃ x y, ∃ h : x ≠ y, e = pairOf x y h := by
  obtain ⟨x,y,h,h'⟩ := card_eq_two.mp e.2
  exact ⟨x,y,h,Subtype.ext h'⟩

omit [Fintype X] in
theorem pair_flip {x y : X} (h : x ≠ y) : pairOf x y h = pairOf y x h.symm := by
  exact Subtype.ext (pair_comm _ _)

omit [Nonempty E] in
theorem lo_le (u : E → ℝ) (e : E) : lo u ≤ u e :=
  csInf_le (Set.finite_range u).bddBelow (Set.mem_range_self _)

omit [Nonempty E] in
theorem le_hi (u : E → ℝ) (e : E) : u e ≤ hi u :=
  le_csSup (Set.finite_range u).bddAbove (Set.mem_range_self _)

theorem lo_eq {u : E → ℝ} {e : E} (h : ∀ f, u e ≤ u f) : lo u = u e :=
  (lo_le _ _).antisymm <| le_csInf (Set.range_nonempty _) (by rintro _ ⟨f,rfl⟩; exact h f)

theorem hi_eq {u : E → ℝ} {e : E} (h : ∀ f, u f ≤ u e) : hi u = u e :=
  le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨f,rfl⟩; exact h f)) (le_hi _ _)

theorem mem_min {u : E → ℝ} {e : E} : e ∈ MinimumSet u ↔ u e = lo u := by
  simp only [MinimumSet, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (lo_eq h).symm, fun h f => h.le.trans (lo_le u f)⟩

theorem mem_max {u : E → ℝ} {e : E} : e ∈ MaximumSet u ↔ u e = hi u := by
  simp only [MaximumSet, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (hi_eq h).symm, fun h f => (le_hi u f).trans h.ge⟩

theorem min_ne (u : E → ℝ) : (MinimumSet u).Nonempty := by
  obtain ⟨e,-,he⟩ := exists_min_image univ u univ_nonempty
  exact ⟨e,mem_min.mpr (lo_eq fun f => he f (mem_univ _)).symm⟩

theorem max_ne (u : E → ℝ) : (MaximumSet u).Nonempty := by
  obtain ⟨e,-,he⟩ := exists_max_image univ u univ_nonempty
  exact ⟨e,mem_max.mpr (hi_eq fun f => he f (mem_univ _)).symm⟩

omit [Nonempty E] [Fintype E] in
theorem radius_eq (u : E → ℝ) : Radius u = hi u - lo u := rfl

omit [Nonempty E] in
theorem diff_le (u : E → ℝ) (e f : E) : u e - u f ≤ Radius u :=
  sub_le_sub (le_hi u e) (lo_le u f)

theorem radius_nn (u : E → ℝ) : 0 ≤ Radius u := by
  obtain ⟨e⟩ := ‹Nonempty E›
  simpa using diff_le u e e

theorem radius_attained (u : E → ℝ) : ∃ e f, Radius u = u e - u f := by
  obtain ⟨e,he⟩ := max_ne u
  obtain ⟨f,hf⟩ := min_ne u
  exact ⟨e,f,by rw [mem_max.mp he,mem_min.mp hf];rfl⟩

theorem radius_le {u : E → ℝ} {d : ℝ} (h : ∀ e f, u e - u f ≤ d) : Radius u ≤ d := by
  obtain ⟨e,f,hef⟩ := radius_attained u
  exact hef.le.trans (h e f)

theorem radius_neg (u : E → ℝ) : Radius (fun e => -u e) = Radius u := by
  apply le_antisymm
  · apply radius_le
    intro e f
    simpa only [neg_sub_neg] using diff_le u f e
  obtain ⟨e,f,hef⟩ := radius_attained u
  simpa only [neg_sub_neg, ← hef] using diff_le (fun e => -u e) f e

theorem radius_sub (u y : E → ℝ) :
    Radius (fun e => u e - y e) ≤ Radius u + Radius y := by
  apply radius_le
  intro e f
  linarith [diff_le u e f, diff_le y f e]

omit [Nonempty E] in
theorem constant_of_radius {y : E → ℝ} (h : Radius y = 0) (e f : E) : y e = y f := by
  linarith [diff_le y e f, diff_le y f e]

theorem distance_to_star {y : E → ℝ} (hy : Radius y = 0) (u : E → ℝ) :
    Radius (fun e => u e - y e) = Radius u := by
  apply le_antisymm
  · simpa [hy] using radius_sub u y
  apply radius_le
  intro e f
  have h := diff_le (fun x => u x - y x) e f
  rw [constant_of_radius hy e f] at h
  linarith

theorem loss_zero (weight : I → ℝ) (data : I → E → ℝ) :
    SampleLoss weight data 0 = ∑ i, weight i * Radius (data i) ^ 2 := by
  simp [SampleLoss,radius_neg]

theorem min_proper {u : E → ℝ} (hu : 0 < Radius u) : MinimumSet u ≠ univ := by
  obtain ⟨x,hx⟩ := max_ne u
  intro h
  have he : u x = lo u := mem_min.mp (h.symm ▸ mem_univ _)
  rw [radius_eq,← mem_max.mp hx,← he] at hu
  simp at hu

end StarStickinessDraft
