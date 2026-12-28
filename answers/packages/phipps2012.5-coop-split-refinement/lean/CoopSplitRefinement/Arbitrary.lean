module

public import CoopSplitRefinement.Perimeter
public import CoopSplitRefinement.Geometry

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

lemma Reach.closed {A : ℕ → Prop}
    (step : ∀ e ∈ G, A e.tail ↔ A e.head) (r : Reach G x y) : A x ↔ A y := by
  obtain ⟨_,p⟩ := r
  induction p with
  | nil => exact Iff.rfl
  | cons e _ ih =>
    obtain ⟨f,hf,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
    · exact (step f hf).trans ih
    · exact (step f hf).symm.trans ih

namespace Cut

def middle : Edge 20 := ⟨14,15,{2,4}⟩

def insideRegion (owner : ℕ → Edge 20) (v : ℕ) : Prop :=
  if v < 28 then v = 14 ∨ v = 15 else owner v = middle

lemma edge_test : ∀ f ∈ network, ∀ t : Fin 20, t ≠ 2 →
    price t ≤ (∑ s ∈ f.labels, price s) →
    ((f.tail = 14 ∨ f.tail = 15) ↔ f = middle) ∧
    ((f.head = 14 ∨ f.head = 15) ↔ f = middle) := by
  decide +kernel

lemma core_test {f : Edge 20} {t : Fin 20} (hf : f ∈ network) (ht : t ≠ 2)
    (hp : price t ≤ (∑ s ∈ f.labels, price s))
    (owner : ℕ → Edge 20) (v : ℕ)
    (d : if v < 28 then v = f.tail ∨ v = f.head else owner v = f) :
    insideRegion owner v ↔ f = middle := by
  unfold insideRegion
  by_cases h : v < 28
  · rw [ite_eq_left h] at d ⊢
    obtain rfl|rfl := d
    · exact (edge_test f hf t ht hp).1
    · exact (edge_test f hf t ht hp).2
  · rw [ite_eq_right h] at d ⊢
    rw [d]

end Cut

/-- `thm:budget` The cheap edges force a failed cut under arbitrary relabelling within their budgets. -/
theorem Proof.arbitrary_labels (H : Graph 20) (h : pieceBudget Cut.network H 28 Cut.price)
    (v : ℕ) (hv : v = 14 ∨ v = 15) (i : Fin 12) :
    ¬Reach (without H 2) v (16+i.val) := by
  obtain ⟨owner, h⟩ := h
  intro p
  have step : ∀ e ∈ without H 2,
      Cut.insideRegion owner e.tail ↔ Cut.insideRegion owner e.head := by
    intro e he
    obtain ⟨he,hn⟩ := List.mem_filter.mp he
    have h2 : (2 : Fin 20) ∉ e.labels := of_decide_eq_true hn
    obtain ⟨f,hf,⟨t,ht⟩,hp,d⟩ := h e he
    have ne : t ≠ 2 := fun eq => h2 (eq ▸ ht)
    have ok := Cut.core_test hf ne (hp t ht) owner
    exact (ok e.tail (d _ (by simp))).trans (ok e.head (d _ (by simp))).symm
  have a : Cut.insideRegion owner v := by
    rw [Cut.insideRegion, ite_eq_left (by omega)]
    exact hv
  have b := (p.closed step).mp a
  rw [Cut.insideRegion, ite_eq_left (by omega)] at b
  omega

set_option maxHeartbeats 5000000 in
/-- `lem:defect` The first example misses a taxon distance for every positive weighting. -/
theorem Proof.metric_defect (w : Fin 20 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    compatible Cut.network Cut.fullBits ∧
    (∀ i j : Fin 12, ∀ a ∈ Cut.input.chords, ∀ s ∈ a.labels,
      gap Cut.fullBits s (16+i.val) (16+j.val) ↔ Cut.separates a i.val j.val) ∧
    ∀ c, PathWeight Cut.network w 16 21 c → hamming w Cut.fullBits 16 21 < c := by
  have h : compatible Cut.network Cut.fullBits := by unfold compatible; decide +kernel
  refine ⟨h, ?_, ?_⟩
  · decide +kernel
  intro d p
  have cut : sealed Cut.network Cut.fullBits {16,0,14} 21 := by decide +kernel
  apply lt_of_le_of_ne (Proof.path_lower_bound _ _ _ h p)
  intro eq
  exact cut.blocked hw h (by simp) (by decide) (eq.symm ▸ p)

end

end CoopSplitRefinement
