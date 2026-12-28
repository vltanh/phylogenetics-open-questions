module

public import GalledTreeChild.Coefficients
import all GalledTreeChild.Defs

public section

namespace GalledTreeChild

/-- Distinct nonleaves require distinct indegree-one children. -/
theorem reticulations_lt_leaves {n k : ℕ} {G : Graph n k} (hG : binaryTC G) :
    k < n := by
  classical
  obtain ⟨hn, _, hdegrees, hchild, hretic⟩ := hG
  let root : V n k := ⟨n, by omega⟩
  have hrootDegree : indeg G root = 0 ∧ outdeg G root = 1 := by
    simpa [root] using (hdegrees root)
  have hroot := hrootDegree.1
  let donors : Finset (V n k) := Finset.univ.filter fun v => ¬ v.val < n
  let chosen : V n k → V n k := fun v =>
    if h : n ≤ v.val then Classical.choose (hchild v h) else root
  have hchosen (v : V n k) (hv : v ∈ donors) :
      (v, chosen v) ∈ G ∧ indeg G (chosen v) = 1 := by
    have hv' : n ≤ v.val := Nat.le_of_not_gt (Finset.mem_filter.mp hv).2
    simpa [chosen, hv'] using Classical.choose_spec (hchild v hv')
  have hinj : (donors : Set (V n k)).InjOn chosen := by
    intro a ha b hb hab
    have ha' := hchosen a ha
    have hb' := hchosen b hb
    let incoming := G.filter fun e => e.2 = chosen a
    have hc : incoming.card ≤ 1 := le_of_eq ha'.2
    have he₁ : (a, chosen a) ∈ incoming := Finset.mem_filter.mpr ⟨ha'.1, rfl⟩
    have he₂ : (b, chosen a) ∈ incoming := Finset.mem_filter.mpr ⟨hab ▸ hb'.1, rfl⟩
    exact congrArg Prod.fst (Finset.card_le_one.mp hc _ he₁ _ he₂)
  let children : Finset (V n k) := donors.image chosen
  let retics : Finset (V n k) := Finset.univ.filter fun v => indeg G v = 2
  have hcdeg (v : V n k) (hv : v ∈ children) : indeg G v = 1 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact (hchosen u hu).2
  have hdisjoint : Disjoint children retics := by
    rw [Finset.disjoint_left]
    intro v hc hr
    have h1 := hcdeg v hc
    have h2 := (Finset.mem_filter.mp hr).2
    omega
  have hsubset : children ∪ retics ⊆ Finset.univ.erase root := by
    intro v hv
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    rcases Finset.mem_union.mp hv with hc | hr
    · simpa [hroot] using hcdeg root hc
    · simpa [hroot] using (Finset.mem_filter.mp hr).2
  have hsize := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdisjoint, Finset.card_erase_of_mem (Finset.mem_univ _)] at hsize
  have hchildren : children.card = donors.card := Finset.card_image_of_injOn hinj
  have htaxa : (Finset.univ.filter (fun v : V n k => v.val < n)).card = n := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega : n ≤ n + 1 + (n + 2 * k - 1))]
  have hdonors := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v : V n k => v.val < n)
  change _ + donors.card = _ at hdonors
  rw [htaxa, Finset.card_univ, Fintype.card_fin] at hdonors
  rw [hchildren, show retics.card = k from hretic, Finset.card_univ, Fintype.card_fin] at hsize
  omega

/-- No binary galled tree-child network has at least as many reticulations as leaves. -/
theorem cell_zero_of_le (n k : ℕ) (hn : n ≤ k) : cell n k = 0 := by
  classical
  unfold cell
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro G _ hG
  exact (not_lt_of_ge hn) (reticulations_lt_leaves hG.1)

/-- The graph count and coefficient formula agree outside the feasible reticulation range. -/
theorem cell_eq_formula_of_le (n k : ℕ) (hn : n ≤ k) :
    (cell n k : ℚ) = formula n k := by
  simp [cell_zero_of_le n k hn, formula_zero_of_le n k hn]

end GalledTreeChild
