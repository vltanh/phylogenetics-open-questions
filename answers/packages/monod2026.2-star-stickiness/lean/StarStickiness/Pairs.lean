module

public import StarStickiness.Basic

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

def TransitivePairs (w : Finset (LeafPair X)) : Prop :=
  ∀ a b c (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    pairOf a b hab ∈ w → pairOf b c hbc ∈ w → pairOf a c hac ∈ w

omit [Fintype X] in
theorem connected_pair {w : Finset (LeafPair X)} {a b : X} (hab : a ≠ b) :
    PairConnected w a b ↔ pairOf a b hab ∈ w := by
  constructor
  · rintro ⟨e,he,ha,hb⟩
    have h : (pairOf a b hab).val ⊆ e.val := by
      intro z hz
      simp only [pairOf,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ha
      exact hb
    have hc : e.val.card ≤ (pairOf a b hab).val.card := by rw [e.2,(pairOf a b hab).2]
    rwa [show pairOf a b hab = e from Subtype.ext (eq_of_subset_of_card_le h hc)]
  exact fun h => ⟨pairOf a b hab,h,by simp [pairOf],by simp [pairOf]⟩

omit [Fintype X] in
theorem closed_path {w : Finset (LeafPair X)} (hw : TransitivePairs w)
    {a b : X} (h : Relation.ReflTransGen (PairConnected w) a b)
    (hab : a ≠ b) : pairOf a b hab ∈ w := by
  induction h with
  | refl => exact False.elim (hab rfl)
  | @tail b c _ hbc ih =>
    by_cases h : b = c
    · subst c
      exact ih hab
    have he := (connected_pair h).mp hbc
    by_cases h' : a = b
    · subst b
      exact he
    exact hw a b c h' hab h (ih h') he

theorem subset_complete (w : Finset (LeafPair X)) : w ⊆ ConnectedCompletion w := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,fun _ ha _ hb => .single ⟨e,he,ha,hb⟩⟩

theorem complete_pair {w : Finset (LeafPair X)} {a b : X} {hab : a ≠ b}
    (h : pairOf a b hab ∈ ConnectedCompletion w) :
    Relation.ReflTransGen (PairConnected w) a b :=
  (mem_filter.mp h).2 a (by simp [pairOf]) b (by simp [pairOf])

theorem complete_of_path {w : Finset (LeafPair X)} {a b : X} (hab : a ≠ b)
    (h : Relation.ReflTransGen (PairConnected w) a b) :
    pairOf a b hab ∈ ConnectedCompletion w := by
  have rev : Relation.ReflTransGen (PairConnected w) b a := by
    clear hab
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨e,he,ha,hb⟩ := h
      exact Relation.ReflTransGen.head ⟨e,he,hb,ha⟩ ih
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [pairOf,mem_insert,mem_singleton]
  rintro x (rfl|rfl) y (rfl|rfl) <;> first | exact .refl | exact h | exact rev

theorem complete_transitive (w : Finset (LeafPair X)) : TransitivePairs (ConnectedCompletion w) :=
  fun _ _ _ _ hac _ ha hb => complete_of_path hac ((complete_pair ha).trans (complete_pair hb))

theorem complete_le {w v : Finset (LeafPair X)} (hv : TransitivePairs v) (h : w ⊆ v) :
    ConnectedCompletion w ⊆ v := by
  intro e he
  obtain ⟨a,b,hab,rfl⟩ := pair_rep e
  refine closed_path hv ?_ hab
  have hp := complete_pair he
  clear he hab
  induction hp with
  | refl => exact .refl
  | tail _ h' ih =>
    obtain ⟨e,he,ha,hb⟩ := h'
    exact ih.tail ⟨e,h he,ha,hb⟩

theorem partition_iff {w : Finset (LeafPair X)} : PartitionSet w ↔ TransitivePairs w := by
  constructor
  · intro h
    exact h ▸ complete_transitive w
  exact fun h => Subset.antisymm (complete_le h (Subset.refl _)) (subset_complete _)

theorem completion_partition (w : Finset (LeafPair X)) : PartitionSet (ConnectedCompletion w) :=
  partition_iff.mpr (complete_transitive w)

theorem low_partition {u : LeafPair X → ℝ} (hu : Ultra u) : PartitionSet (MinimumSet u) := by
  apply partition_iff.mpr
  intro a b c hab hac hbc he hf
  have : Nonempty (LeafPair X) := ⟨pairOf a b hab⟩
  have h := hu a b c hab hac hbc
  rw [mem_min.mp he,mem_min.mp hf,max_self] at h
  exact mem_min.mpr (h.antisymm (lo_le _ _))

theorem hit_max [Nonempty (LeafPair X)] {u : LeafPair X → ℝ} (hu : Ultra u) (w : Finset (LeafPair X)) :
    (MaximumSet u ∩ ConnectedCompletion w).Nonempty ↔ (MaximumSet u ∩ w).Nonempty := by
  constructor
  · intro h
    by_contra hn
    let safe := univ.filter (fun e => u e < hi u)
    have hs : TransitivePairs safe := by
      intro a b c hab hac hbc he hf
      exact mem_filter.mpr ⟨mem_univ _,(hu a b c hab hac hbc).trans_lt
        (max_lt_iff.mpr ⟨(mem_filter.mp he).2,(mem_filter.mp hf).2⟩)⟩
    have hw : w ⊆ safe := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (le_hi _ _)
        (fun eq => hn ⟨e,mem_inter.mpr ⟨mem_max.mpr eq,he⟩⟩)⟩
    obtain ⟨e,he⟩ := h
    have lt := (mem_filter.mp (complete_le hs hw (mem_inter.mp he).2)).2
    exact (ne_of_lt lt) (mem_max.mp (mem_inter.mp he).1)
  rintro ⟨e,he⟩
  exact ⟨e,mem_inter.mpr ⟨(mem_inter.mp he).1,subset_complete w (mem_inter.mp he).2⟩⟩

theorem complete_slope_internal [Nonempty (LeafPair X)]
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (w : Finset (LeafPair X)) :
    SampleSlope weight data (ConnectedCompletion w) ≤ SampleSlope weight data w := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (radius_nn _))
  unfold RayDifference
  rw [if_congr (hit_max (hu i) w) rfl rfl]
  apply sub_le_sub_left
  split
  · rename_i h
    rw [ite_eq_left (h.trans (subset_complete w))]
  split <;> simp


theorem Proofs.completing_pairs_reduces_slope
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (w : Finset (LeafPair X)) :
    SampleSlope weight data (ConnectedCompletion w) ≤ SampleSlope weight data w := by
  by_cases hn : Nonempty (LeafPair X)
  · exact complete_slope_internal weight data hw hu w
  have he : ConnectedCompletion w = w := by
    ext e
    exact False.elim (hn ⟨e⟩)
  rw [he]

end StarStickinessDraft
