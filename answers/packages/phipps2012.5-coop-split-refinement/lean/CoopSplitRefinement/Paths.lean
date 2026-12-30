module

public import CoopSplitRefinement.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

lemma LabelStep.flip (e : LabelStep G x y tags) : LabelStep G y x tags := by
  obtain ⟨e, h, rfl, he⟩ := e
  exact ⟨e, h, rfl, he.symm⟩

lemma LabelStep.path (e : LabelStep G x y tags) :
    PathWeight G w x y (∑ s ∈ tags, w s) := by
  simpa using PathWeight.cons e (PathWeight.nil (G := G) (w := w) y)

lemma PathWeight.join (p : PathWeight G w x y a) (q : PathWeight G w y z b) :
    PathWeight G w x z (a+b) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => rw [add_assoc]; exact PathWeight.cons e (ih q)

lemma PathWeight.flip (p : PathWeight G w x y a) : PathWeight G w y x a := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => rw [add_comm]; exact ih.join e.flip.path

lemma Reach.refl (G : Graph m) (x : ℕ) : Reach G x x := ⟨0, .nil _⟩

lemma Reach.trans (h : Reach G x y) (g : Reach G y z) : Reach G x z := by
  obtain ⟨_, p⟩ := h
  obtain ⟨_, q⟩ := g
  exact ⟨_, p.join q⟩

lemma Reach.flip (h : Reach G x y) : Reach G y x := by
  obtain ⟨_, p⟩ := h
  exact ⟨_, p.flip⟩

lemma PathWeight.lift (p : PathWeight G w x y a)
    (h : ∀ e ∈ G, PathWeight H w e.tail e.head (∑ s ∈ e.labels, w s)) :
    PathWeight H w x y a := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    obtain ⟨e, he, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := e
    · exact (h e he).join ih
    · exact (h e he).flip.join ih

def mark (s t : Fin m) : ℝ≥0 := if t = s then 1 else 0

lemma mark_zero : (∑ t ∈ tags, mark s t) = 0 ↔ s ∉ tags := by
  classical
  by_cases h : s ∈ tags <;> simp [mark, sum_ite_eq', h]

lemma cut_zero : Reach (without G s) x y ↔ PathWeight G (mark s) x y 0 := by
  constructor
  · rintro ⟨_, p⟩
    induction p with
    | nil => exact .nil _
    | cons e _ ih =>
      obtain ⟨e, he, rfl, h⟩ := e
      have ⟨he, hn⟩ := List.mem_filter.mp he
      have E : LabelStep G _ _ e.labels := ⟨e, he, rfl, h⟩
      simpa [(mark_zero (s := s)).mpr (of_decide_eq_true hn)] using PathWeight.cons E ih
  · intro p
    generalize hz : (0 : ℝ≥0) = c at p
    induction p with
    | nil => exact .refl _ _
    | cons e _ ih =>
      obtain ⟨e, he, rfl, h⟩ := e
      obtain ⟨hl, hr⟩ := add_eq_zero.mp hz.symm
      have he' : e ∈ without G s := List.mem_filter.mpr ⟨he, decide_eq_true (mark_zero.mp hl)⟩
      have E : LabelStep (without G s) _ _ e.labels := ⟨e, he', rfl, h⟩
      exact Reach.trans ⟨_, E.path⟩ (ih hr.symm)

lemma xor_swap (a b : Finset (Fin m)) : xorLabels a b = xorLabels b a :=
  union_comm _ _

lemma compatible.eq {bits : ℕ → Finset (Fin m)} (h : compatible G bits)
    (e : LabelStep G x y tags) : tags = xorLabels (bits x) (bits y) := by
  obtain ⟨e, he, rfl, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact h e he
  · exact (h e he).trans (xor_swap ..)

lemma gap_iff (bits : ℕ → Finset (Fin m)) (s : Fin m) (x y : ℕ) :
    gap bits s x y ↔ (s ∈ bits x) ≠ (s ∈ bits y) := by
  simp only [gap, xorLabels, mem_union, mem_sdiff, ne_eq, propext_iff]
  tauto

lemma hamming_sum (w : Fin m → ℝ≥0) (bits : ℕ → Finset (Fin m)) (x y : ℕ) :
    hamming w bits x y = ∑ s, if gap bits s x y then w s else 0 := by
  rw [hamming, ← sum_filter]
  congr 1
  apply Finset.ext
  intro t
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

lemma hamming_triangle (w : Fin m → ℝ≥0) (bits : ℕ → Finset (Fin m)) (x y z : ℕ) :
    hamming w bits x z ≤ hamming w bits x y + hamming w bits y z := by
  rw [hamming_sum, hamming_sum, hamming_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  simp only [gap_iff]
  by_cases hx : t ∈ bits x <;> by_cases hy : t ∈ bits y <;> by_cases hz : t ∈ bits z <;>
    simp [hx, hy, hz]

/-- `lem:bound` The weighted symmetric difference bounds every walk. -/
theorem Proof.path_lower_bound (G : Graph m) (w : Fin m → ℝ≥0)
    (bits : ℕ → Finset (Fin m)) (hb : compatible G bits)
    {x y : ℕ} {c : ℝ≥0} (hp : PathWeight G w x y c) :
    hamming w bits x y ≤ c := by
  induction hp with
  | nil => simp [hamming, xorLabels]
  | @cons x y z tags a e _ ih =>
    rw [hb.eq e]
    exact (hamming_triangle w bits x y z).trans (add_le_add le_rfl ih)

end

end CoopSplitRefinement
