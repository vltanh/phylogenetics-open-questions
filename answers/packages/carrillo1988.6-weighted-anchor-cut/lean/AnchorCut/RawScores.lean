module
public import AnchorCut.Defs
@[expose] public section
noncomputable section
namespace AnchorCut

variable {R α : Type*} {p W : Nat}

lemma letterAt_anchor (s : Fin p → α) (A : Placement R p W) (j : Fin p) :
    letterAt s A (A.anchor j) = some (s j) := by
  classical
  unfold letterAt
  split
  next h =>
    congr 2
    exact A.anchor.injective (Classical.choose_spec h)
  next h => exact (h ⟨j,rfl⟩).elim

lemma letterAt_off (s : Fin p → α) (A : Placement R p W) (c : Fin W)
    (h : ¬∃ j, A.anchor j = c) : letterAt s A c = none := by
  simp [letterAt,h]

lemma letterAt_canonical (s : Fin p → α) (f : R → Fin p) (c : Fin p) :
    letterAt s (canonical f) c = some (s c) :=
  letterAt_anchor s (canonical f) c

lemma pairRaw_eq (x : R → α) (A : Placement R p W) (u v : R) (d : Price α)
    (h0 : d none none = 0) :
    pairRaw x A u v d = if A.singleton u = A.singleton v then
      d (some (x u)) (some (x v)) else d (some (x u)) none + d none (some (x v)) := by
  classical
  split_ifs with h
  · have point : ∀ c, d (singleAt x A u c) (singleAt x A v c) =
        if A.singleton u = c then d (some (x u)) (some (x v)) else 0 := by
      intro c
      by_cases hc : A.singleton u = c <;> simp [singleAt, ← h,hc,h0]
    simp only [pairRaw,point]
    simp
  · have point : ∀ c, d (singleAt x A u c) (singleAt x A v c) =
        (if A.singleton u = c then d (some (x u)) none else 0) +
        (if A.singleton v = c then d none (some (x v)) else 0) := by
      intro c
      by_cases hu : A.singleton u = c <;> by_cases hv : A.singleton v = c
      · exact (h (hu.trans hv.symm)).elim
      all_goals simp [singleAt,hu,hv,h0]
    simp only [pairRaw,point,Finset.sum_add_distrib]
    simp

lemma sum_letterAt (s : Fin p → α) (A : Placement R p W) (φ : Option α → ℝ)
    (h0 : φ none = 0) : ∑ c, φ (letterAt s A c) = ∑ j, φ (some (s j)) := by
  classical
  let image : Finset (Fin W) := Finset.univ.image A.anchor
  have hg : ∑ c ∈ image, φ (letterAt s A c) = ∑ c, φ (letterAt s A c) := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro c _ hc
    have hoff : ¬∃ j, A.anchor j = c := by
      intro ⟨j,hj⟩
      exact hc (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
    rw [letterAt_off s A c hoff]
    exact h0
  rw [← hg]
  unfold image
  rw [Finset.sum_image]
  · simp only [letterAt_anchor]
  · intro j _ k _ h
    exact A.anchor.injective h

lemma anchorRaw_eq (s : Fin p → α) (x : R → α) (A : Placement R p W) (i : R)
    (d : Price α) (h0 : d none none = 0) :
    anchorRaw s x A i d = (∑ j, d (some (s j)) none) +
      d (letterAt s A (A.singleton i)) (some (x i)) - d (letterAt s A (A.singleton i)) none := by
  classical
  have point : ∀ c, d (letterAt s A c) (singleAt x A i c) =
      d (letterAt s A c) none + if A.singleton i = c then
        d (letterAt s A (A.singleton i)) (some (x i)) - d (letterAt s A (A.singleton i)) none else 0 := by
    intro c
    by_cases hc : A.singleton i = c
    · subst c
      simp [singleAt]
    · simp [singleAt,hc]
  simp only [anchorRaw,point,Finset.sum_add_distrib]
  rw [sum_letterAt s A (fun a => d a none) h0]
  simp
  ring

lemma unary_eq (s : Fin p → α) (x : R → α) (d : R → Price α) (i : R) (j : Fin p) :
    unary s x d i j = (∑ t, d i (some (s t)) none) +
      d i (some (s j)) (some (x i)) - d i (some (s j)) none := by
  classical
  have hsum : (∑ t, if t = j then 0 else d i (some (s t)) none) =
      (∑ t, d i (some (s t)) none) - d i (some (s j)) none := by
    have point : ∀ t, (if t = j then 0 else d i (some (s t)) none) =
        d i (some (s t)) none - if t = j then d i (some (s j)) none else 0 := by
      intro t
      by_cases h : t = j <;> simp [h]
    simp only [point,Finset.sum_sub_distrib]
    simp
  unfold unary
  rw [hsum]
  ring

lemma anchorRaw_canonical (s : Fin p → α) (x : R → α) (f : R → Fin p) (i : R)
    (d : Price α) (h0 : d none none = 0) :
    anchorRaw s x (canonical f) i d = (∑ j, d (some (s j)) none) +
      d (some (s (f i))) (some (x i)) - d (some (s (f i))) none := by
  rw [anchorRaw_eq s x (canonical f) i d h0]
  rw [letterAt_canonical]
  rfl

lemma pairRaw_mapped_le (x : R → α) (A : Placement R p W) (u v : R) (d : Price α)
    (hd : metricCost d) (g : Fin W → Fin p) :
    pairRaw x (canonical (g ∘ A.singleton)) u v d ≤ pairRaw x A u v d := by
  classical
  rw [pairRaw_eq _ _ _ _ _ (hd.2.2.1 none), pairRaw_eq _ _ _ _ _ (hd.2.2.1 none)]
  dsimp only [canonical,Function.comp_apply]
  by_cases h : A.singleton u = A.singleton v
  · simp [h]
  · by_cases hg : g (A.singleton u) = g (A.singleton v)
    · simpa [h,hg] using hd.2.2.2 (some (x u)) none (some (x v))
    · simp [h,hg]

lemma anchorRaw_mapped_le (s : Fin p → α) (x : R → α) (A : Placement R p W)
    (i : R) (d : Price α) (hd : metricCost d) (g : Fin W → Fin p)
    (hg : ∀ j, s (g (A.anchor j)) = s j) :
    anchorRaw s x (canonical (g ∘ A.singleton)) i d ≤ anchorRaw s x A i d := by
  classical
  rw [anchorRaw_canonical _ _ _ _ _ (hd.2.2.1 none), anchorRaw_eq _ _ _ _ _ (hd.2.2.1 none)]
  dsimp only [Function.comp_apply]
  by_cases h : ∃ j, A.anchor j = A.singleton i
  · obtain ⟨j,hj⟩ := h
    rw [← hj,letterAt_anchor,hg]
  · rw [letterAt_off s A _ h, hd.2.2.1 none]
    have ht := hd.2.2.2 (some (s (g (A.singleton i)))) none (some (x i))
    linarith

end AnchorCut
