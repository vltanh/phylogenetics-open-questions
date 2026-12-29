import OpenBookHulls.Algebra

namespace OpenBookHulls

variable {d k m : ℕ} (D : Sample d k m)

theorem mem_original {i : Fin k} {p : Point d} : p ∈ original D i ↔
    ∃ a, D.point a = p ∧ (D.page a = i ∨ (D.point a).2 = 0) := by
  classical
  simp only [original, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  aesop

theorem mem_spineInputs {p : Point d} : p ∈ spineInputs D ↔
    ∃ a, D.point a = p ∧ (D.point a).2 = 0 := by
  classical
  simp only [spineInputs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  aesop

theorem mem_crossings {p : Point d} : p ∈ crossings D ↔
    ∃ a b, D.page a ≠ D.page b ∧ 0 < (D.point a).2 ∧
      0 < (D.point b).2 ∧ crossing (D.point a) (D.point b) = p := by
  classical
  simp only [crossings, crossPairs, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  aesop

theorem original_nonnegative {i : Fin k} {p : Point d} (hp : p ∈ original D i) :
    0 ≤ p.2 := by
  rcases (mem_original D).1 hp with ⟨a, rfl, ha⟩
  exact D.height_nonneg a

theorem crossings_on_spine {p : Point d} (hp : p ∈ crossings D) : p.2 = 0 := by
  rcases (mem_crossings D).1 hp with ⟨a, b, hab, ha, hb, rfl⟩
  rfl

theorem seeds_on_spine {p : Point d} (hp : p ∈ spineSeeds D) : p.2 = 0 := by
  classical
  rcases Finset.mem_union.1 hp with hp | hp
  · rcases (mem_spineInputs D).1 hp with ⟨a, rfl, ha⟩
    exact ha
  · exact crossings_on_spine D hp

theorem seeds_subset_generators (i : Fin k) : spineSeeds D ⊆ generators D i := by
  classical
  intro p hp
  rcases Finset.mem_union.1 hp with hp | hp
  · rcases (mem_spineInputs D).1 hp with ⟨a, rfl, ha⟩
    exact Finset.mem_union_left _ ((mem_original D).2 ⟨a, rfl, Or.inr ha⟩)
  · exact Finset.mem_union_right _ hp

theorem generators_nonnegative {i : Fin k} {p : Point d}
    (hp : p ∈ generators D i) : 0 ≤ p.2 := by
  classical
  rcases Finset.mem_union.1 hp with hp | hp
  · exact original_nonnegative D hp
  · rw [crossings_on_spine D hp]

theorem generators_zero_in_seeds {i : Fin k} {p : Point d}
    (hp : p ∈ generators D i) (hp0 : p.2 = 0) : p ∈ spineSeeds D := by
  classical
  rcases Finset.mem_union.1 hp with hp | hp
  · rcases (mem_original D).1 hp with ⟨a, rfl, ha⟩
    exact Finset.mem_union_left _ ((mem_spineInputs D).2 ⟨a, rfl, hp0⟩)
  · exact Finset.mem_union_right _ hp

theorem positive_generator_original {i : Fin k} {p : Point d}
    (hp : p ∈ generators D i) (hp0 : 0 < p.2) :
    ∃ a, D.point a = p ∧ D.page a = i := by
  classical
  rcases Finset.mem_union.1 hp with hp | hp
  · rcases (mem_original D).1 hp with ⟨a, rfl, ha | ha⟩
    · exact ⟨a, rfl, ha⟩
    · linarith
  · have h := crossings_on_spine D hp
    linarith

theorem generator_crossing {i j : Fin k} (hij : i ≠ j) {p q : Point d}
    (hp : p ∈ generators D i) (hq : q ∈ generators D j)
    (hp0 : 0 < p.2) (hq0 : 0 < q.2) : crossing p q ∈ spineSeeds D := by
  classical
  rcases positive_generator_original D hp hp0 with ⟨a, rfl, ha⟩
  rcases positive_generator_original D hq hq0 with ⟨b, rfl, hb⟩
  apply Finset.mem_union_right
  apply (mem_crossings D).2
  exact ⟨a, b, by simpa [ha, hb] using hij, hp0, hq0, rfl⟩

theorem cell_bookConvex : BookConvex (cell D) := by
  classical
  let Z : Set (Point d) := convexHull ℝ (spineSeeds D : Set (Point d))
  have hZ : Convex ℝ Z := convex_convexHull _ _
  have hZi : ∀ i, Z ⊆ cell D i := by
    intro i
    exact convexHull_mono (seeds_subset_generators D i)
  have hzero : ∀ i p, p ∈ generators D i → p.2 = 0 → p ∈ Z := by
    intro i p hp hp0
    exact subset_convexHull ℝ _ (generators_zero_in_seeds D hp hp0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i p hp
    exact hull_nonnegative (fun p hp => generators_nonnegative D hp) hp
  · intro i
    exact convex_convexHull _ _
  · intro i j p hp hp0
    exact hZi j (hull_boundary hZ (fun p hp => generators_nonnegative D hp)
      (hzero i) hp hp0)
  · intro i j r p q hij hp hq hp0 hq0
    apply hZi r
    exact crossing_two_hulls hZ
      (fun p hp => generators_nonnegative D hp)
      (fun q hq => generators_nonnegative D hq)
      (hzero i) (hzero j)
      (fun p hp q hq hp0 hq0 => subset_convexHull ℝ _
        (generator_crossing D hij hp hq hp0 hq0)) hp hq hq0

theorem cell_contains : ContainsSample D (cell D) := by
  classical
  intro i p hp
  exact subset_convexHull ℝ _ (Finset.mem_union_left _ hp)

theorem generators_in_convex {C : Fin k → Set (Point d)} (hC : BookConvex C)
    (hD : ContainsSample D C) (i : Fin k) :
    (generators D i : Set (Point d)) ⊆ C i := by
  classical
  intro p hp
  rcases Finset.mem_union.1 hp with hp | hp
  · exact hD i hp
  · rcases (mem_crossings D).1 hp with ⟨a, b, hab, ha, hb, rfl⟩
    exact hC.cross (D.page a) (D.page b) i (D.point a) (D.point b) hab
      (hD _ ((mem_original D).2 ⟨a, rfl, Or.inl rfl⟩))
      (hD _ ((mem_original D).2 ⟨b, rfl, Or.inl rfl⟩)) ha hb

/-- The exact page-by-page hull formula. No closure operator appears on the right:
it is the ordinary convex hull of the explicitly listed finite generators. -/
theorem hull_formula (i : Fin k) : geodesicHull D i = cell D i := by
  apply Set.Subset.antisymm
  · intro p hp
    exact hp (cell D) (cell_bookConvex D) (cell_contains D)
  · intro p hp C hC hD
    exact convexHull_min (generators_in_convex D hC hD i) (hC.page_convex i) hp

theorem spine_formula (i : Fin k) :
    {p ∈ geodesicHull D i | p.2 = 0} =
      convexHull ℝ (spineSeeds D : Set (Point d)) := by
  classical
  rw [hull_formula]
  apply Set.Subset.antisymm
  · intro p hp
    exact hull_boundary (convex_convexHull _ _)
      (fun p hp => generators_nonnegative D hp)
      (fun p hp hp0 => subset_convexHull ℝ _ (generators_zero_in_seeds D hp hp0))
      hp.1 hp.2
  · intro p hp
    refine ⟨convexHull_mono (seeds_subset_generators D i) hp, ?_⟩
    have hc : Convex ℝ {p : Point d | p.2 = 0} := by
      intro p hp q hq a b ha hb hab
      change a * p.2 + b * q.2 = 0
      simp [show p.2 = 0 from hp, show q.2 = 0 from hq]
    exact convexHull_min (t := {p : Point d | p.2 = 0}) (fun p hp => seeds_on_spine D hp) hc hp

end OpenBookHulls
