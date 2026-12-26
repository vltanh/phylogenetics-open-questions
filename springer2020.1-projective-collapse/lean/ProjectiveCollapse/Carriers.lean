import ProjectiveCollapse.Bounds

/-! Finite full-genealogy equivariance used by the carrier coupling.
The continuous-time n-lineage MSC measure and conditional exchangeability
are constructed in the manuscript, not silently postulated as a score gap. -/
noncomputable section
namespace ProjectiveCollapse

theorem carrier_count_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).focalCount = t.focalCount := by
  induction t with
  | tip a => cases a <;> rfl
  | join x l y r hl hr => simp [CarrierTree.rename, CarrierTree.focalCount, hl, hr]

theorem carrier_set_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).focalSet = t.focalSet.image p := by
  induction t with
  | tip a => cases a <;> simp [CarrierTree.rename, CarrierTree.focalSet]
  | join x l y r hl hr =>
      simp [CarrierTree.rename, CarrierTree.focalSet, hl, hr, Finset.image_union]

theorem carrier_cluster_rename (p : Equiv.Perm (Fin 4))
    (t : CarrierTree) (s : Finset (Fin 4)) :
    (t.rename p).cluster (s.image p) ↔ t.cluster s := by
  induction t with
  | tip a =>
      change ((CarrierTree.tip a).rename p).focalSet = s.image p ↔
        (CarrierTree.tip a).focalSet = s
      rw [carrier_set_rename, Finset.image_inj p.injective]
  | join x l y r hl hr =>
      change ((CarrierTree.join x l y r).rename p).focalSet = s.image p ∨
        (l.rename p).cluster (s.image p) ∨ (r.rename p).cluster (s.image p) ↔
        (CarrierTree.join x l y r).focalSet = s ∨ l.cluster s ∨ r.cluster s
      rw [carrier_set_rename, Finset.image_inj p.injective, hl, hr]

theorem carrier_displays_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree)
    (a b c d : Fin 4) :
    (t.rename p).displays (p a) (p b) (p c) (p d) ↔ t.displays a b c d := by
  have hab := carrier_cluster_rename p t {a,b}
  have hcd := carrier_cluster_rename p t {c,d}
  simpa [CarrierTree.displays] using or_congr hab hcd

theorem carrier_inner_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).innerEdges = t.innerEdges := by
  induction t with
  | tip a => rfl
  | join x l y r hl hr =>
      simp [CarrierTree.rename, CarrierTree.innerEdges, carrier_count_rename, hl, hr]

theorem carrier_path_rename (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    (t.rename p).pathEdges = t.pathEdges := by
  cases t with
  | tip a => rfl
  | join x l y r =>
      simp [CarrierTree.rename, CarrierTree.pathEdges, carrier_count_rename,
        carrier_inner_rename, CarrierTree.innerEdges]

theorem carrier_swap_bc (t : CarrierTree) :
    (t.rename carrierSwapBC).displays 0 2 1 3 ↔ t.displays 0 1 2 3 := by
  simpa [carrierSwapBC] using carrier_displays_rename carrierSwapBC t 0 1 2 3

theorem carrier_swap_ac (t : CarrierTree) :
    (t.rename carrierSwapAC).displays 2 1 0 3 ↔ t.displays 0 1 2 3 := by
  simpa [carrierSwapAC] using carrier_displays_rename carrierSwapAC t 0 1 2 3

theorem carrier_singleton_no_inner (t : CarrierTree) (h : t.focalCount ≤ 1) :
    t.innerEdges = [] := by
  revert h
  induction t with
  | tip a => intro h; rfl
  | join x l y r hl hr =>
      intro h
      have hs : l.focalCount + r.focalCount ≤ 1 := h
      have hL : l.focalCount ≤ 1 := by omega
      have hR : r.focalCount ≤ 1 := by omega
      have hnL : l.focalCount ≠ 2 := by omega
      have hnR : r.focalCount ≠ 2 := by omega
      simp [CarrierTree.innerEdges, hnL, hnR, hl hL, hr hR]

theorem carrier_count_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1) (t : CarrierTree) :
    (t.inflate decoration).focalCount = t.focalCount := by
  induction t with
  | tip a => cases a <;> simp [CarrierTree.inflate, CarrierTree.focalCount, hd]
  | join x l y r hl hr =>
      simp [CarrierTree.inflate, CarrierTree.focalCount, hl, hr]

theorem carrier_inner_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1) (t : CarrierTree) :
    (t.inflate decoration).innerEdges = t.innerEdges := by
  induction t with
  | tip a =>
      cases a with
      | none => rfl
      | some a =>
          exact carrier_singleton_no_inner (decoration a) (by simp [hd])
  | join x l y r hl hr =>
      simp [CarrierTree.inflate, CarrierTree.innerEdges,
        carrier_count_inflate decoration hd, hl, hr]

theorem carrier_path_inflate (decoration : Fin 4 → CarrierTree)
    (hd : ∀ a, (decoration a).focalCount = 1)
    (t : CarrierTree) (ht : t.focalCount = 4) :
    (t.inflate decoration).pathEdges = t.pathEdges := by
  cases t with
  | tip a => cases a <;> simp [CarrierTree.focalCount] at ht
  | join x l y r =>
      simp [CarrierTree.inflate, CarrierTree.pathEdges, CarrierTree.innerEdges,
        carrier_count_inflate decoration hd, carrier_inner_inflate decoration hd]

theorem carrier_count_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).focalCount = t.focalCount := by
  induction t generalizing f with
  | tip a => rfl
  | join x l y r hl hr =>
      simp [CarrierTree.changeOuter, CarrierTree.focalCount, hl, hr]

theorem carrier_inner_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).innerEdges = t.innerEdges := by
  induction t generalizing f with
  | tip a => rfl
  | join x l y r hl hr =>
      by_cases hL : l.focalCount = 2 <;> by_cases hR : r.focalCount = 2 <;>
        simp [CarrierTree.changeOuter, CarrierTree.innerEdges,
          carrier_count_change_outer, hl, hr, hL, hR]

theorem carrier_path_change_outer (f : List Bool → ℝ → ℝ) (t : CarrierTree) :
    (t.changeOuter f).pathEdges = t.pathEdges := by
  cases t with
  | tip a => rfl
  | join x l y r =>
      by_cases hL : l.focalCount = 2 <;> by_cases hR : r.focalCount = 2 <;>
        simp [CarrierTree.changeOuter, CarrierTree.pathEdges, CarrierTree.innerEdges,
          carrier_count_change_outer, carrier_inner_change_outer, hL, hR]

theorem full_threshold_carrier_invariant (τ : ℝ)
    (p : Equiv.Perm (Fin 4)) (t : CarrierTree) :
    fullThresholdWeight τ (t.rename p).pathEdges = fullThresholdWeight τ t.pathEdges := by
  rw [carrier_path_rename]

theorem full_threshold_of_long_edge (τ l : ℝ) (ls : List ℝ)
    (hl : l ∈ ls) (hτ : τ ≤ l) : fullThresholdWeight τ ls = 1 := by
  simp [fullThresholdWeight, show ∃ x ∈ ls, τ ≤ x from ⟨l, hl, hτ⟩]

end ProjectiveCollapse
