module

public import PLRDiameter.HeightDefs
public import PLRDiameter.PopulationCapacities
public import PLRDiameter.GraftMetrics

@[expose] public section

namespace PLRDiameter.SpeciesShape

theorem deepest_mem_leaves (S : SpeciesShape) (p : Path) :
    p ++ S.deepest ∈ S.leaves p := by
  induction S generalizing p with
  | tip => simp [deepest, leaves]
  | fork l r il ir =>
      by_cases h : r.height ≤ l.height
      · simp only [deepest, ite_eq_left h, leaves, List.mem_append]
        exact Or.inl (by simpa [List.append_assoc] using il (p ++ [false]))
      · simp only [deepest, ite_eq_right h, leaves, List.mem_append]
        exact Or.inr (by simpa [List.append_assoc] using ir (p ++ [true]))

theorem length_deepest (S : SpeciesShape) : S.deepest.length = S.height := by
  induction S with
  | tip => rfl
  | fork l r il ir =>
      by_cases h : r.height ≤ l.height
      · simp [deepest, h, height, il, Nat.add_comm]
      · have h' : l.height ≤ r.height := by omega
        simp [deepest, h, height, max_eq_right h', ir, Nat.add_comm]

theorem total_concentrated_zero (S : SpeciesShape) (p q : Path) (m : Nat)
    (hq : q ∉ S.leaves p) : S.total p (concentrated q m) = 0 := by
  induction S generalizing p with
  | tip =>
      have hne : p ≠ q := by simpa [leaves, eq_comm] using hq
      simp [total, genes, concentrated, hne]
  | fork l r il ir =>
      have hl : q ∉ l.leaves (p ++ [false]) := fun h => hq (List.mem_append_left _ h)
      have hr : q ∉ r.leaves (p ++ [true]) := fun h => hq (List.mem_append_right _ h)
      rw [total_fork, il _ hl, ir _ hr]

/-- A single nonempty species population at a deepest leaf attains every
edge on that root-to-leaf path and occupies no other species. -/
theorem concentrated_deepest (S : SpeciesShape) (p : Path) (m : Nat) (hm : 0 < m) :
    S.total p (concentrated (p ++ S.deepest) m) = m ∧
    S.occupied p (concentrated (p ++ S.deepest) m) = 1 ∧
    S.belowCapacity p (concentrated (p ++ S.deepest) m) = (m - 1) * S.height := by
  induction S generalizing p with
  | tip => simp [deepest, total, genes, occupied, belowCapacity, height, concentrated, hm]
  | fork l r il ir =>
      by_cases h : r.height ≤ l.height
      · let q := (p ++ [false]) ++ l.deepest
        have hl := il (p ++ [false])
        change l.total (p ++ [false]) (concentrated q m) = m ∧
          l.occupied (p ++ [false]) (concentrated q m) = 1 ∧
          l.belowCapacity (p ++ [false]) (concentrated q m) = (m - 1) * l.height at hl
        have hmem : q ∈ l.leaves (p ++ [false]) := deepest_mem_leaves l _
        have hnot : q ∉ r.leaves (p ++ [true]) := by
          intro hr
          exact branches_disjoint p q ⟨leaves_prefix l _ hmem, leaves_prefix r _ hr⟩
        have hz := total_concentrated_zero r (p ++ [true]) q m hnot
        have ho := (occupied_zero_iff_total_zero r (p ++ [true]) (concentrated q m)).mpr hz
        have hb := belowCapacity_zero_of_total_zero hz
        have he : p ++ (l.fork r).deepest = q := by simp [deepest, h, q, List.append_assoc]
        rw [he]
        simp only [total_fork, occupied, belowCapacity, hl.1, hl.2.1, hl.2.2, hz, ho, hb]
        simp [height, max_eq_left h, Nat.mul_add]
      · let q := (p ++ [true]) ++ r.deepest
        have hr := ir (p ++ [true])
        change r.total (p ++ [true]) (concentrated q m) = m ∧
          r.occupied (p ++ [true]) (concentrated q m) = 1 ∧
          r.belowCapacity (p ++ [true]) (concentrated q m) = (m - 1) * r.height at hr
        have hmem : q ∈ r.leaves (p ++ [true]) := deepest_mem_leaves r _
        have hnot : q ∉ l.leaves (p ++ [false]) := by
          intro hl
          exact branches_disjoint p q ⟨leaves_prefix l _ hl, leaves_prefix r _ hmem⟩
        have hz := total_concentrated_zero l (p ++ [false]) q m hnot
        have ho := (occupied_zero_iff_total_zero l (p ++ [false]) (concentrated q m)).mpr hz
        have hb := belowCapacity_zero_of_total_zero hz
        have he : p ++ (l.fork r).deepest = q := by simp [deepest, h, q, List.append_assoc]
        have h' : l.height ≤ r.height := by omega
        rw [he]
        simp only [total_fork, occupied, belowCapacity, hr.1, hr.2.1, hr.2.2, hz, ho, hb]
        simp [height, max_eq_right h', Nat.mul_add]

theorem J_concentrated_deepest (S : SpeciesShape) (m : Nat) (hm : 0 < m) :
    J S.leafSet assignment (S.genes [] (concentrated S.deepest m)) =
      (m - 1) * S.height := by
  rw [J_genes_eq_belowCapacity]
  simpa using (concentrated_deepest S [] m hm).2.2

end PLRDiameter.SpeciesShape
