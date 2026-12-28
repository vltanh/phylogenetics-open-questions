import AnomalyScore.Defs

namespace AnomalyScore

variable {A B : Type*}

lemma resolved_add {s t u : ℝ} (h : Resolved s t u) (k : ℝ) :
    Resolved (s + k) (t + k) (u + k) := by
  simpa [Resolved] using h

lemma resolved_of_translate {s t u S T U : ℝ} (h : Resolved s t u) (k : ℝ)
    (hs : S = s + k) (ht : T = t + k) (hu : U = u + k) : Resolved S T U := by
  rw [hs, ht, hu]
  exact resolved_add h k

lemma choose_add (s t k : ℝ) : choose (s + k) (t + k) = choose s t := by
  simp [choose]

/-- The literal graft remains a tree metric.  The proof checks the eight
triangle configurations and sixteen quartet configurations of a bipartition. -/
theorem graft_isTreeMetric {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (a : A) (b : B) : IsTreeMetric (graftDist d a b) := by
  constructor
  · intro x
    cases x <;> simp [graftDist, hd.self]
  · intro x y
    cases x <;> cases y <;> simp [graftDist, hd.symm]
  · intro x y
    cases x <;> cases y
    · exact hd.nonneg _ _
    · rename_i x y
      dsimp [graftDist]
      linarith [hd.nonneg (Sum.inl x) (Sum.inr b),
        hd.nonneg (Sum.inl a) (Sum.inr y)]
    · rename_i x y
      dsimp [graftDist]
      linarith [hd.nonneg (Sum.inl y) (Sum.inr b),
        hd.nonneg (Sum.inl a) (Sum.inr x)]
    · exact hd.nonneg _ _
  · intro x y z
    cases x <;> cases y <;> cases z
    · rename_i x y z
      dsimp [graftDist]
      exact hd.triangle (.inl x) (.inl y) (.inl z)
    · rename_i x y z
      dsimp [graftDist]
      linarith [hd.triangle (.inl x) (.inl y) (.inr b)]
    · rename_i x y z
      dsimp [graftDist]
      have h := hd.triangle (.inl x) (.inr b) (.inl z)
      rw [hd.symm (.inr b) (.inl z)] at h
      linarith [hd.nonneg (.inl a) (.inr y)]
    · rename_i x y z
      dsimp [graftDist]
      linarith [hd.triangle (.inl a) (.inr y) (.inr z)]
    · rename_i x y z
      dsimp [graftDist]
      have h := hd.triangle (.inl z) (.inl y) (.inr b)
      rw [hd.symm (.inl z) (.inl y)] at h
      linarith
    · rename_i x y z
      dsimp [graftDist]
      have h := hd.triangle (.inr x) (.inl a) (.inr z)
      rw [hd.symm (.inr x) (.inl a)] at h
      linarith [hd.nonneg (.inl y) (.inr b)]
    · rename_i x y z
      dsimp [graftDist]
      have h := hd.triangle (.inl a) (.inr y) (.inr x)
      rw [hd.symm (.inr y) (.inr x)] at h
      linarith
    · rename_i x y z
      dsimp [graftDist]
      exact hd.triangle (.inr x) (.inr y) (.inr z)
  · intro w x y z h
    cases w <;> cases x <;> cases y <;> cases z
    · rename_i w x y z
      simpa only [graftDist] using hd.resolved (.inl w) (.inl x) (.inl y) (.inl z) h
    · rename_i w x y z
      have hp := hd.resolved (.inl w) (.inl x) (.inl y) (.inr b) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (1 + d (.inl a) (.inr z)) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      have hp := hd.resolved (.inl w) (.inl x) (.inr b) (.inl z) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (1 + d (.inl a) (.inr y)) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      dsimp [graftDist]
      left
      constructor
      · have hA := hd.triangle (.inl w) (.inr b) (.inl x)
        have hB := hd.triangle (.inr y) (.inl a) (.inr z)
        rw [hd.symm (.inr b) (.inl x)] at hA
        rw [hd.symm (.inr y) (.inl a)] at hB
        linarith
      · ring
    · rename_i w x y z
      have hp := hd.resolved (.inl w) (.inr b) (.inl y) (.inl z) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (1 + d (.inl a) (.inr x)) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      dsimp [graftDist]
      right; left
      constructor
      · have hA := hd.triangle (.inl w) (.inr b) (.inl y)
        have hB := hd.triangle (.inr x) (.inl a) (.inr z)
        rw [hd.symm (.inr b) (.inl y)] at hA
        rw [hd.symm (.inr x) (.inl a)] at hB
        linarith
      · ring
    · rename_i w x y z
      dsimp [graftDist]
      right; right
      constructor
      · have hA := hd.triangle (.inl w) (.inr b) (.inl z)
        have hB := hd.triangle (.inr x) (.inl a) (.inr y)
        rw [hd.symm (.inr b) (.inl z)] at hA
        rw [hd.symm (.inr x) (.inl a)] at hB
        linarith
      · ring
    · rename_i w x y z
      have hp := hd.resolved (.inl a) (.inr x) (.inr y) (.inr z) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (d (.inl w) (.inr b) + 1) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      have hp := hd.resolved (.inr b) (.inl x) (.inl y) (.inl z) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (1 + d (.inl a) (.inr w)) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      dsimp [graftDist]
      right; right
      constructor
      · have hA := hd.triangle (.inl x) (.inr b) (.inl y)
        have hB := hd.triangle (.inr w) (.inl a) (.inr z)
        rw [hd.symm (.inr b) (.inl y)] at hA
        rw [hd.symm (.inr w) (.inl a)] at hB
        linarith
      · ring
    · rename_i w x y z
      dsimp [graftDist]
      right; left
      constructor
      · have hA := hd.triangle (.inl x) (.inr b) (.inl z)
        have hB := hd.triangle (.inr w) (.inl a) (.inr y)
        rw [hd.symm (.inr b) (.inl z)] at hA
        rw [hd.symm (.inr w) (.inl a)] at hB
        linarith
      · ring
    · rename_i w x y z
      have hp := hd.resolved (.inr w) (.inl a) (.inr y) (.inr z) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (d (.inl x) (.inr b) + 1) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      dsimp [graftDist]
      left
      constructor
      · have hA := hd.triangle (.inl y) (.inr b) (.inl z)
        have hB := hd.triangle (.inr w) (.inl a) (.inr x)
        rw [hd.symm (.inr b) (.inl z)] at hA
        rw [hd.symm (.inr w) (.inl a)] at hB
        linarith
      · ring
    · rename_i w x y z
      have hp := hd.resolved (.inr w) (.inr x) (.inl a) (.inr z) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (d (.inl y) (.inr b) + 1) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      have hp := hd.resolved (.inr w) (.inr x) (.inr y) (.inl a) (by simpa [Distinct4] using h)
      refine resolved_of_translate hp (d (.inl z) (.inr b) + 1) ?_ ?_ ?_ <;>
        simp only [graftDist, hd.symm] <;> ring
    · rename_i w x y z
      simpa only [graftDist] using hd.resolved (.inr w) (.inr x) (.inr y) (.inr z) h

lemma topology_inside_left (d : A ⊕ B → A ⊕ B → ℝ) (a : A) (b : B)
    (w x y z : A) :
    topology (graftDist d a b) (.inl w) (.inl x) (.inl y) (.inl z) =
      topology d (.inl w) (.inl x) (.inl y) (.inl z) := rfl

lemma topology_inside_right (d : A ⊕ B → A ⊕ B → ℝ) (a : A) (b : B)
    (w x y z : B) :
    topology (graftDist d a b) (.inr w) (.inr x) (.inr y) (.inr z) =
      topology d (.inr w) (.inr x) (.inr y) (.inr z) := rfl

lemma topology_three_left (d : A ⊕ B → A ⊕ B → ℝ) (a : A) (b v : B)
    (w x y : A) :
    topology (graftDist d a b) (.inl w) (.inl x) (.inl y) (.inr v) =
      topology d (.inl w) (.inl x) (.inl y) (.inr b) := by
  unfold topology
  have h₁ : graftDist d a b (.inl w) (.inl x) +
      graftDist d a b (.inl y) (.inr v) =
      (d (.inl w) (.inl x) + d (.inl y) (.inr b)) +
        (1 + d (.inl a) (.inr v)) := by simp only [graftDist]; ring
  have h₂ : graftDist d a b (.inl w) (.inl y) +
      graftDist d a b (.inl x) (.inr v) =
      (d (.inl w) (.inl y) + d (.inl x) (.inr b)) +
        (1 + d (.inl a) (.inr v)) := by simp only [graftDist]; ring
  rw [h₁, h₂, choose_add]

lemma topology_three_right {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (a v : A) (b : B) (w x y : B) :
    topology (graftDist d a b) (.inr w) (.inr x) (.inr y) (.inl v) =
      topology d (.inr w) (.inr x) (.inr y) (.inl a) := by
  unfold topology
  have h₁ : graftDist d a b (.inr w) (.inr x) +
      graftDist d a b (.inr y) (.inl v) =
      (d (.inr w) (.inr x) + d (.inr y) (.inl a)) +
        (d (.inl v) (.inr b) + 1) := by
    simp only [graftDist, hd.symm]
    ring
  have h₂ : graftDist d a b (.inr w) (.inr y) +
      graftDist d a b (.inr x) (.inl v) =
      (d (.inr w) (.inr y) + d (.inr x) (.inl a)) +
        (d (.inl v) (.inr b) + 1) := by
    simp only [graftDist, hd.symm]
    ring
  rw [h₁, h₂, choose_add]

lemma topology_two_two {d : A ⊕ B → A ⊕ B → ℝ} (hd : IsTreeMetric d)
    (a : A) (b : B) (w x : A) (y z : B) :
    topology (graftDist d a b) (.inl w) (.inl x) (.inr y) (.inr z) = .first := by
  have hA := hd.triangle (.inl w) (.inr b) (.inl x)
  have hB := hd.triangle (.inr y) (.inl a) (.inr z)
  rw [hd.symm (.inr b) (.inl x)] at hA
  rw [hd.symm (.inr y) (.inl a)] at hB
  have hlt : graftDist d a b (.inl w) (.inl x) +
      graftDist d a b (.inr y) (.inr z) <
      graftDist d a b (.inl w) (.inr y) +
      graftDist d a b (.inl x) (.inr z) := by
    dsimp [graftDist]
    linarith
  simp only [topology, choose, if_pos hlt]

end AnomalyScore
