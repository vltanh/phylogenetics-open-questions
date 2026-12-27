module

public import ThresholdCutoff.Defs

@[expose] public section

open ThresholdCutoff Finset

namespace ThresholdCutoffProof

/-- Theorem 1. Determination from representative and exchange witnesses. -/
theorem exact_cutoff {X : Type} (D : Distance X) (depth q : ℚ)
    (treeQuartet : Quartet X → Prop) (representative : Quartet X → Prop)
    (determines : (Quartet X → Prop) → Prop)
    (hmon : ∀ A B, (∀ s, A s → B s) → determines A → determines B)
    (hrep : determines representative)
    (hwidth : ∀ s, representative s → treeQuartet s ∧ quartetWidth D s ≤ depth)
    (hnni : q < depth → ¬ determines (fun s => treeQuartet s ∧ quartetWidth D s ≤ q)) :
    determines (fun s => treeQuartet s ∧ quartetWidth D s ≤ q) ↔ depth ≤ q := by
  constructor
  · exact fun h => le_of_not_gt (fun hlt => hnni hlt h)
  · intro h
    exact hmon _ _ (fun s hs => ⟨(hwidth s hs).1,(hwidth s hs).2.trans h⟩) hrep

/-- Theorem 2. Strict four-point comparisons survive the perturbation. -/
theorem four_point_stability (δ ab ce ac be ae bc ab' ce' ac' be' ae' bc' : ℚ)
    (herrors : |ab' - ab| ≤ δ ∧ |ce' - ce| ≤ δ ∧ |ac' - ac| ≤ δ ∧
      |be' - be| ≤ δ ∧ |ae' - ae| ≤ δ ∧ |bc' - bc| ≤ δ)
    (hgap : ab + ce + 4 * δ < min (ac + be) (ae + bc)) :
    ab' + ce' < min (ac' + be') (ae' + bc') := by
  simp only [abs_le] at herrors
  rw [lt_min_iff] at hgap ⊢
  constructor <;> linarith

/-- Theorem 2. The first successful observed width is in the certified interval. -/
theorem first_successful_cutoff {X : Type} [Fintype X] (d : Distance X) (depth δ q q₀ : ℚ)
    (complete conflicts : ℚ → Prop)
    (hfirst : firstAt d (fun q => complete q ∨ conflicts q) q)
    (hwidth : ∃ x y, x ≠ y ∧ q₀ = d x y)
    (hgood : q₀ ≤ depth + δ ∧ complete q₀)
    (hclean : ∀ q' ≤ q₀, ¬ conflicts q')
    (hinsufficient : ∀ q' < depth - δ, ¬ complete q') :
    complete q ∧ ¬ conflicts q ∧ depth - δ ≤ q ∧ q ≤ depth + δ := by
  obtain ⟨x,y,hxy,rfl⟩ := hwidth
  have hu := hfirst.2.2 x y hxy (.inl hgood.2)
  have hn := hclean _ hu
  have hc := hfirst.2.1.resolve_right hn
  exact ⟨hc,hn,le_of_not_gt (fun h => hinsufficient _ h hc),hu.trans hgood.1⟩

/-- Theorem 3. The true metric supplies an intermediate graph. -/
theorem oracle_graph_sandwich {X : Type} (d D : Distance X) (depth δ q : ℚ)
    (hδ : 0 ≤ δ) (hq : q ≤ depth + δ) (hgood : goodShort d D (depth + 3 * δ) δ) :
    (∀ x y, thresholdEdge d q x y → thresholdEdge D (q + δ) x y) ∧
    ∀ x y, thresholdEdge D (q + δ) x y → thresholdEdge d (q + 2 * δ) x y := by
  constructor
  · rintro x y ⟨hxy,h⟩
    have hmin := (min_le_left (d x y) (D x y)).trans (show d x y ≤ depth + 3*δ by linarith)
    exact ⟨hxy,by linarith [(abs_le.mp (hgood x y hxy hmin)).1]⟩
  · rintro x y ⟨hxy,h⟩
    have hmin := (min_le_right (d x y) (D x y)).trans
      (show D x y ≤ depth + 3*δ by linarith)
    exact ⟨hxy,by linarith [(abs_le.mp (hgood x y hxy hmin)).2]⟩

/-- Equation (3). A common rescaling gives unit strict margins. -/
theorem normalize_completion {X E : Type} [Fintype X] [Fintype E] (d : Distance X)
    (path : X → X → Finset E) (u : E → ℚ) (q t r : ℚ)
    (hpos : ∀ e, 0 < u e)
    (hinclude : ∀ x y, thresholdEdge d q x y → pathDistance path u x y ≤ r)
    (hexclude : ∀ x y, x ≠ y → t < d x y → r < pathDistance path u x y) :
    ∃ u' r', feasibleCompletion d path q t r' u' := by
  classical
  let gaps := univ.filter fun p : X × X => p.1 ≠ p.2 ∧ t < d p.1 p.2
  let F := insert (1 : ℚ) (univ.image u ∪ gaps.image
    (fun p => pathDistance path u p.1 p.2 - r))
  have hp (x) (hx : x ∈ F) : 0 < x := by
    rcases mem_insert.mp hx with hx|hx
    · rw [hx]; norm_num
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hx
      exact hpos e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact sub_pos.mpr (hexclude _ _ (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)
  obtain ⟨z,hz,hmin⟩ := F.exists_min_image id (by exact ⟨1,mem_insert_self _ _⟩)
  have h := hp z hz
  have hscale (x y) :
      pathDistance path (fun e => u e / z) x y = pathDistance path u x y / z := by
    rw [pathDistance, pathDistance, sum_div]
  refine ⟨fun e => u e / z, r / z, fun e => (one_le_div h).mpr ?_, ?_, ?_⟩
  · exact hmin _ (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨e,mem_univ _,rfl⟩)))
  · intro x y he
    rw [hscale]
    exact div_le_div_of_nonneg_right (hinclude _ _ he) h.le
  · intro x y hxy he
    have hx : z ≤ pathDistance path u x y - r := hmin _
      (mem_insert_of_mem <| mem_union_right _ <| mem_image.mpr
        ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy,he⟩,rfl⟩)
    rw [hscale,← le_sub_iff_add_le',← sub_div]
    exact (one_le_div h).mpr hx

/-- Equation (4). Inclusion of every feasible metric threshold graph. -/
theorem completion_sandwich {X E : Type} (d : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (q t r : ℚ) (hf : feasibleCompletion d path q t r u) :
    (∀ x y, thresholdEdge d q x y → thresholdEdge (pathDistance path u) r x y) ∧
    ∀ x y, thresholdEdge (pathDistance path u) r x y → thresholdEdge d t x y := by
  constructor
  · exact fun x y h => ⟨h.1,hf.2.1 x y h⟩
  · rintro x y ⟨hxy,h⟩
    refine ⟨hxy,le_of_not_gt fun he => ?_⟩
    linarith [hf.2.2 _ _ hxy he]

/-- Theorem 3. True pairwise diameter for each completion edge. -/
theorem completion_diameter {X E : Type} (d D : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (depth δ q t r : ℚ)
    (hgood : goodShort d D (depth + 3 * δ) δ)
    (hf : feasibleCompletion d path q t r u)
    (hq : q ≤ depth + δ) (ht : t ≤ q + 2 * δ) :
    ∀ x y, thresholdEdge (pathDistance path u) r x y →
      thresholdEdge D (depth + 4 * δ) x y := by
  intro x y he
  obtain ⟨hxy,h⟩ := (completion_sandwich _ _ _ _ _ _ hf).2 x y he
  have hmin := (min_le_left (d x y) (D x y)).trans (show d x y ≤ depth + 3*δ by linarith)
  exact ⟨hxy,by linarith [(abs_le.mp (hgood x y hxy hmin)).1]⟩

end ThresholdCutoffProof
