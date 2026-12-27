module

public import CoopSplitRefinement.Optimal
public import CoopSplitRefinement.Subdivision

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

namespace Witness

variable {w : Fin 6 → ℝ≥0}

lemma labels : compatible witness coreBits := by
  unfold compatible
  decide +kernel

lemma ids : coreBelow witness 9 := by
  unfold coreBelow
  decide +kernel

lemma side : ∀ (s : Fin 6) (i : Fin 7), s ∈ coreBits i.val ↔ originalSide s i := by
  decide +kernel

lemma target_eq (w : Fin 6 → ℝ≥0) (i j : Fin 7) :
    target w i j = hamming w coreBits i.val j.val := by
  rw [hamming_sum]
  unfold target
  apply sum_congr rfl
  intro t _
  simp only [gap_iff, side]

def active (j : Fin 7) : Finset ℕ :=
  if j.val = 3 then (range 9).erase 7 else range 9

set_option maxHeartbeats 1000000 in
lemma steps : ∀ j : Fin 7, ∀ v ∈ active j, v ≠ j.val →
    advance witness coreBits (active j) v j.val := by
  decide +kernel

lemma terminal (w : Fin 6 → ℝ≥0) (i j : Fin 7) :
    IsDistance witness w i.val j.val (target w i j) := by
  rw [target_eq]
  refine ⟨advance.exact_path w labels (steps j) ?_,
    fun _ p => Proof.path_lower_bound _ _ _ labels p⟩
  unfold active
  split <;> simp only [mem_erase, mem_range] <;> omega

def startSide (i : Fin 7) (j : Fin 7) : Finset ℕ :=
  if i.val = 1 ∧ j.val = 4 then {1, 7} else {i.val}

set_option maxHeartbeats 2000000 in
lemma necessity :
    ∀ e ∈ witness, ∃ i j : Fin 7,
      i.val ∈ startSide i j ∧ j.val ∉ startSide i j ∧
      sealed (witness.filter (· ≠ e)) coreBits (startSide i j) j.val := by
  decide +kernel

lemma essential (hw : ∀ s, 0 < w s) (e : Edge 6) (he : e ∈ witness) :
    ∃ i j : Fin 7, ¬ IsDistance (witness.filter (· ≠ e)) w i.val j.val (target w i j) := by
  obtain ⟨i, j, hi, hj, h⟩ := necessity e he
  refine ⟨i,j,?_⟩
  rw [target_eq]
  intro k
  exact h.blocked hw (fun f hf => labels f (List.mem_filter.mp hf).1) hi hj k.1

lemma cost73 (w : Fin 6 → ℝ≥0) : hamming w coreBits 7 3 = w 3 + w 4 := by
  have h : xorLabels (coreBits 7) (coreBits 3) = {3, 4} := by decide +kernel
  simp [hamming, h]

lemma step7 :
    ∀ e ∈ witness,
      (e.tail = 7 → ∃ i ∈ ({0,1} : Finset (Fin 6)),
        i ∈ e.labels ∧ i ∈ xorLabels (coreBits e.head) (coreBits 3)) ∧
      (e.head = 7 → ∃ i ∈ ({0,1} : Finset (Fin 6)),
        i ∈ e.labels ∧ i ∈ xorLabels (coreBits e.tail) (coreBits 3)) := by
  decide +kernel

lemma cost_lower {v : ℕ} {L : Finset (Fin 6)} (e : LabelStep witness 7 v L)
    (p : PathWeight witness w v 3 c) :
    w 3 + w 4 + 2 * min (w 0) (w 1) ≤ (∑ i ∈ L, w i) + c := by
  have d : ∃ i ∈ ({0,1} : Finset (Fin 6)),
      i ∈ L ∧ i ∈ xorLabels (coreBits v) (coreBits 3) := by
    obtain ⟨f, hf, rfl, ⟨h, rfl⟩ | ⟨rfl,h⟩⟩ := e
    · exact (step7 f hf).1 h
    · exact (step7 f hf).2 h
  obtain ⟨i, hi, hl, hd⟩ := d
  have hmin : min (w 0) (w 1) ≤ w i := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  rw [← cost73]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin zero_le))
    (le_trans (repeat_cost w labels e hl hd)
      (add_le_add le_rfl (Proof.path_lower_bound _ _ _ labels p)))

lemma cost_upper (w : Fin 6 → ℝ≥0) :
    PathWeight witness w 7 3 (w 3 + w 4 + 2 * min (w 0) (w 1)) := by
  rcases le_total (w 0) (w 1) with h|h
  · have e : LabelStep witness 7 1 {0} := by unfold LabelStep; decide +kernel
    have p := advance.exact_path w labels (steps 3)
      (x := 1) (by decide +kernel)
    have E : xorLabels (coreBits 1) (coreBits (3 : Fin 7).val) = {0,3,4} := by decide +kernel
    have r := e.path.join p
    simp only [hamming, E, sum_singleton] at r
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton] at r
    rw [min_eq_left h]
    convert r using 1
    · rfl
    · ring
  · have e : LabelStep witness 7 8 {1,4} := by unfold LabelStep; decide +kernel
    have p := advance.exact_path w labels (steps 3)
      (x := 8) (by decide +kernel)
    have E : xorLabels (coreBits 8) (coreBits (3 : Fin 7).val) = {1,3} := by decide +kernel
    have r := e.path.join p
    simp only [hamming, E] at r
    rw [sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton] at r
    rw [min_eq_right h]
    convert r using 1
    · rfl
    · ring

lemma distance (w : Fin 6 → ℝ≥0) :
    IsDistance witness w 7 3 (w 3 + w 4 + 2 * min (w 0) (w 1)) := by
  refine ⟨cost_upper w, ?_⟩
  intro a p
  change PathWeight witness w 7 3 a at p
  cases p with
  | cons e r => exact cost_lower e r

end Witness

/-- `thm:metric` Original taxon distances are exact and the interior distance has a positive excess. -/
theorem Proof.witness_distances (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    compatible witness coreBits ∧
    (∀ i j : Fin 7, IsDistance witness w i.val j.val (target w i j)) ∧
    (∀ e ∈ witness, ∃ i j : Fin 7,
      ¬ IsDistance (witness.filter (· ≠ e)) w i.val j.val (target w i j)) ∧
    hamming w coreBits 7 3 = w 3 + w 4 ∧
    IsDistance witness w 7 3 (w 3 + w 4 + 2 * min (w 0) (w 1)) := by
  exact ⟨Witness.labels, Witness.terminal w, Witness.essential hw, Witness.cost73 w,
    Witness.distance w⟩

/-- `lem:gap` The excess persists for every order of subdivision. -/
theorem Proof.witness_no_geodesic_subdivision (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s)
    (orders : Fin witness.length → List (Fin 6)) (ho : ValidOrders witness orders) :
    ¬ IsDistance (refined witness 9 orders) w 7 3 (hamming w coreBits 7 3) := by
  rw [Proof.subdivision_distance witness 9 Witness.ids orders ho w 7 3 (by decide) (by decide)]
  obtain ⟨_, _, _, eq, dist⟩ := Proof.witness_distances w hw
  rw [eq]
  intro h
  have positive : 0 < 2 * min (w 0) (w 1) :=
    mul_pos (by norm_num) (lt_min (hw 0) (hw 1))
  exact (lt_add_of_pos_right _ positive).ne (h.unique dist)

end

end CoopSplitRefinement
