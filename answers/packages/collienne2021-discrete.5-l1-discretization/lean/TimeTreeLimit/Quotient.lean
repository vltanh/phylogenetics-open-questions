import TimeTreeLimit.Metric

/-! Independence of ranked binary refinements at glued zero-time faces. -/
namespace TimeTreeLimit

noncomputable section

theorem chamber_adj_symm {N : ℕ} {i : Slot N} {c d : RankedChamber N}
    (h : ChamberAdj i c d) : ChamberAdj i d c := by
  exact ⟨Ne.symm h.1,fun k hk => (h.2 k hk).symm⟩

def reverseWalk {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x y} :
    Walk Adj x y → Walk Adj y x
  | .nil c u hu => .nil c u hu
  | .segment c u v hu hv tail =>
      appendWalk (reverseWalk symm tail) (.segment c v u hv hu (.nil c u hu))
  | .facet c d i u hu tie edge tail =>
      appendWalk (reverseWalk symm tail)
        (.facet d c i u hu tie (symm i c d edge) (.nil c u hu))

theorem reverseWalk_l1_cost {N : ℕ} {C : Type*} {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x y} (w : Walk Adj x y) :
    walkCost l1 (reverseWalk symm w) = walkCost l1 w := by
  induction w with
  | nil c u hu => simp [reverseWalk,walkCost]
  | segment c u v hu hv tail ih =>
      simp only [reverseWalk,appendWalk_cost,walkCost,add_zero,ih]
      rw [l1_symm v u]
      ring
  | facet c d i u hu tie edge tail ih =>
      simp [reverseWalk,appendWalk_cost,walkCost,ih]

theorem distance_l1_prepend_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x z y}
    (pfx : Walk Adj x z) (paths : Nonempty (Walk Adj z y)) :
    distance Adj l1 x y ≤ walkCost l1 pfx + distance Adj l1 z y := by
  have h : distance Adj l1 x y-walkCost l1 pfx ≤ distance Adj l1 z y := by
    apply le_csInf
    · rcases paths with ⟨w⟩
      exact ⟨walkCost l1 w,⟨w,rfl⟩⟩
    · rintro r ⟨w,rfl⟩
      have h := distance_l1_le_walk (appendWalk pfx w)
      rw [appendWalk_cost] at h
      linarith
  linarith

theorem distance_l1_append_bound {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop} {x z y}
    (suffix : Walk Adj z y) (paths : Nonempty (Walk Adj x z)) :
    distance Adj l1 x y ≤ distance Adj l1 x z + walkCost l1 suffix := by
  have h : distance Adj l1 x y-walkCost l1 suffix ≤ distance Adj l1 x z := by
    apply le_csInf
    · rcases paths with ⟨w⟩
      exact ⟨walkCost l1 w,⟨w,rfl⟩⟩
    · rintro r ⟨w,rfl⟩
      have h := distance_l1_le_walk (appendWalk w suffix)
      rw [appendWalk_cost] at h
      linarith
  linarith

/-- Any finite sequence of zero-time face identifications leaves distances
unchanged, at both endpoints. -/
theorem zero_refinement_invariance {N : ℕ} {C : Type*}
    {Adj : Slot N → C → C → Prop}
    (symm : ∀ i c d, Adj i c d → Adj i d c) {x x' y y'}
    (px : Walk Adj x x') (py : Walk Adj y y')
    (hx : walkCost l1 px = 0) (hy : walkCost l1 py = 0)
    (paths : Nonempty (Walk Adj x' y')) :
    distance Adj l1 x y = distance Adj l1 x' y' := by
  let rx := reverseWalk symm px
  let ry := reverseWalk symm py
  have hrx : walkCost l1 rx = 0 := by exact (reverseWalk_l1_cost symm px).trans hx
  have hry : walkCost l1 ry = 0 := by exact (reverseWalk_l1_cost symm py).trans hy
  have pxy : Nonempty (Walk Adj x y) := by
    rcases paths with ⟨w⟩
    exact ⟨appendWalk px (appendWalk w ry)⟩
  have px'y : Nonempty (Walk Adj x' y) := by
    rcases paths with ⟨w⟩
    exact ⟨appendWalk w ry⟩
  have pxy' : Nonempty (Walk Adj x y') := by
    rcases pxy with ⟨w⟩
    exact ⟨appendWalk w py⟩
  have h1 := distance_l1_prepend_bound px px'y
  have h2 := distance_l1_append_bound ry paths
  have h3 := distance_l1_prepend_bound rx pxy'
  have h4 := distance_l1_append_bound py pxy
  rw [hx] at h1
  rw [hry] at h2
  rw [hrx] at h3
  rw [hy] at h4
  linarith

end

end TimeTreeLimit
