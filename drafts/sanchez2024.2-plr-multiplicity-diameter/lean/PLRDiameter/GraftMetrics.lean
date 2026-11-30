module

public import PLRDiameter.GraftReconciliation

@[expose] public section

namespace PLRDiameter.SpeciesShape

theorem total_fork (l r : SpeciesShape) (p : Path) (c : Path → Nat) :
    (SpeciesShape.fork l r).total p c = l.total (p ++ [false]) c + r.total (p ++ [true]) c := by
  simp [total, genes]

theorem graft_none_total {S : SpeciesShape} {p : Path} {c : Path → Nat}
    (h : S.graft p c = none) : S.total p c = 0 := by
  simp [total, (graft_none_iff S p c).mp h]

theorem graft_total_pos {S : SpeciesShape} {p : Path} {c : Path → Nat}
    {g : GeneTree Gene} (h : S.graft p c = some g) : 0 < S.total p c := by
  rw [total, ← graft_leaves h]
  exact List.length_pos_iff.mpr (GeneTree.leaves_nonempty (graft_branching h))

theorem occupied_zero_iff_total_zero (S : SpeciesShape) (p : Path) (c : Path → Nat) :
    S.occupied p c = 0 ↔ S.total p c = 0 := by
  induction S generalizing p with
  | tip =>
      simp only [occupied, total, genes, List.length_map, List.length_range]
      split <;> omega
  | fork l r ihl ihr =>
      simp only [occupied, total_fork, Nat.add_eq_zero, ihl, ihr]

theorem belowCapacity_zero_of_total_zero {S : SpeciesShape} {p : Path} {c : Path → Nat}
    (h : S.total p c = 0) : S.belowCapacity p c = 0 := by
  induction S generalizing p with
  | tip => rfl
  | fork l r ihl ihr =>
      rw [total_fork, Nat.add_eq_zero] at h
      simp [belowCapacity, h.1, h.2, ihl h.1, ihr h.2]

theorem graft_occupied_pos {S : SpeciesShape} {p : Path} {c : Path → Nat}
    {g : GeneTree Gene} (h : S.graft p c = some g) : 0 < S.occupied p c := by
  have ht := graft_total_pos h
  have hz := occupied_zero_iff_total_zero S p c
  omega

theorem depth_node (p : Path) (e : Event) (l r : GeneTree Gene) :
    (GeneTree.node p e [l, r]).mapDepthSum assignment =
      p.length + l.mapDepthSum assignment + r.mapDepthSum assignment := by
  simp [GeneTree.mapDepthSum, GeneTree.internals, GeneTree.species, Nat.add_assoc]

theorem spec_node (p : Path) (l r : GeneTree Gene) :
    (GeneTree.node p .speciation [l, r]).specCount = 1 + l.specCount + r.specCount := by
  simp [GeneTree.specCount, GeneTree.internals, GeneTree.label, Nat.add_assoc, Nat.add_comm]

/-- Every edge capacity is attained by the grafted gene topology. -/
theorem graft_mapDepthSum {S : SpeciesShape} {p : Path} {c : Path → Nat}
    {g : GeneTree Gene} (hg : S.graft p c = some g) :
    g.mapDepthSum assignment = p.length * (S.total p c - 1) + S.belowCapacity p c := by
  induction S generalizing p g with
  | tip =>
      cases hc : c p with
      | zero => simp [graft, hc] at hg
      | succ n =>
          have he : copies p n = g := by simpa [graft, hc] using hg
          subst g
          simp [copies_depth, total, genes, hc, belowCapacity]
  | fork l r ihl ihr =>
      cases hgl : l.graft (p ++ [false]) c with
      | none =>
          have hzero := graft_none_total hgl
          have hbzero := belowCapacity_zero_of_total_zero hzero
          cases hgr : r.graft (p ++ [true]) c with
          | none => simp [graft, hgl, hgr] at hg
          | some gr =>
              have he : gr = g := by simpa [graft, hgl, hgr] using hg
              subst g
              rw [ihr hgr]
              simp [total_fork, belowCapacity, hzero, hbzero, Nat.add_mul,
                Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      | some gl =>
          cases hgr : r.graft (p ++ [true]) c with
          | none =>
              have hzero := graft_none_total hgr
              have hbzero := belowCapacity_zero_of_total_zero hzero
              have he : gl = g := by simpa [graft, hgl, hgr] using hg
              subst g
              rw [ihl hgl]
              simp [total_fork, belowCapacity, hzero, hbzero, Nat.add_mul,
                Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          | some gr =>
              have he : GeneTree.node p .speciation [gl, gr] = g := by
                simpa [graft, hgl, hgr] using hg
              subst g
              have hlpos := graft_total_pos hgl
              have hrpos := graft_total_pos hgr
              have hcount : l.total (p ++ [false]) c + r.total (p ++ [true]) c - 1 =
                  (l.total (p ++ [false]) c - 1) + (r.total (p ++ [true]) c - 1) + 1 := by omega
              rw [depth_node, ihl hgl, ihr hgr, total_fork, hcount]
              simp only [belowCapacity, List.length_append, List.length_singleton,
                Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
              omega

/-- Exactly k-1 represented species branching events remain after pruning. -/
theorem graft_specCount {S : SpeciesShape} {p : Path} {c : Path → Nat}
    {g : GeneTree Gene} (hg : S.graft p c = some g) :
    g.specCount = S.occupied p c - 1 := by
  induction S generalizing p g with
  | tip =>
      cases hc : c p with
      | zero => simp [graft, hc] at hg
      | succ n =>
          have he : copies p n = g := by simpa [graft, hc] using hg
          subst g
          simp [copies_specCount, occupied, hc]
  | fork l r ihl ihr =>
      cases hgl : l.graft (p ++ [false]) c with
      | none =>
          have hzero := (occupied_zero_iff_total_zero l (p ++ [false]) c).mpr (graft_none_total hgl)
          cases hgr : r.graft (p ++ [true]) c with
          | none => simp [graft, hgl, hgr] at hg
          | some gr =>
              have he : gr = g := by simpa [graft, hgl, hgr] using hg
              subst g
              simpa [occupied, hzero] using ihr hgr
      | some gl =>
          cases hgr : r.graft (p ++ [true]) c with
          | none =>
              have hzero := (occupied_zero_iff_total_zero r (p ++ [true]) c).mpr (graft_none_total hgr)
              have he : gl = g := by simpa [graft, hgl, hgr] using hg
              subst g
              simpa [occupied, hzero] using ihl hgl
          | some gr =>
              have he : GeneTree.node p .speciation [gl, gr] = g := by
                simpa [graft, hgl, hgr] using hg
              subst g
              have hlpos := graft_occupied_pos hgl
              have hrpos := graft_occupied_pos hgr
              rw [spec_node, ihl hgl, ihr hgr, occupied]
              omega

end PLRDiameter.SpeciesShape
