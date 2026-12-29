module

public import OneComponentNormal.GraphDefs
public import OneComponentNormal.Normalization

@[expose] public noncomputable section

namespace OneComponentNormal.Core

theorem nodes_expand (t : Core) : t.nodes = {t} + t.children.bind nodes := by
  cases t <;> simp [nodes, children]

theorem marks_expand (t : Core) : t.marks = t.hybrids + t.children.bind marks := by
  cases t <;> simp [hybrids, children]

theorem mem_nodes_self (t : Core) : t ∈ t.nodes := by
  rw [nodes_expand]
  exact Multiset.mem_add.mpr (Or.inl (by simp))

theorem size_child {t u : Core} (hu : u ∈ t.children) : u.size < t.size := by
  cases t <;> simp only [children, Multiset.notMem_zero, Multiset.mem_singleton,
    Multiset.mem_add] at hu
  · subst u; simp [size]
  · rcases hu with rfl | rfl <;> simp [size]

theorem nodes_size {t u : Core} (hu : u ∈ t.nodes) : u.size ≤ t.size := by
  induction t with
  | leaf a =>
    simp only [nodes, Multiset.mem_singleton] at hu
    exact le_of_eq (congrArg size hu)
  | mark x t ih =>
    simp only [nodes, Multiset.mem_add, Multiset.mem_singleton] at hu
    rcases hu with rfl | h
    · exact le_rfl
    · have := ih h
      simp only [size]
      omega
  | fork a b ha hb =>
    simp only [nodes, Multiset.mem_add, Multiset.mem_singleton] at hu
    rcases hu with rfl | h | h
    · exact le_rfl
    · have := ha h
      simp only [size]
      omega
    · have := hb h
      simp only [size]
      omega

theorem subtree_min {t u : Core} (hu : u ∈ t.nodes) : u.minLeaf ∈ t.leaves := by
  induction t with
  | leaf a =>
    simp only [nodes, Multiset.mem_singleton] at hu
    subst u
    exact minLeaf_mem _
  | mark x t ih =>
    simp only [nodes, Multiset.mem_add, Multiset.mem_singleton] at hu
    rcases hu with rfl | h
    · exact minLeaf_mem _
    · exact ih h
  | fork a b ha hb =>
    simp only [nodes, Multiset.mem_add, Multiset.mem_singleton] at hu
    rcases hu with rfl | h | h
    · exact minLeaf_mem _
    · exact Multiset.mem_add.mpr (Or.inl (ha h))
    · exact Multiset.mem_add.mpr (Or.inr (hb h))

theorem root_not_child_nodes (t : Core) : t ∉ t.children.bind nodes := by
  intro h
  obtain ⟨u, hu, htu⟩ := Multiset.mem_bind.mp h
  exact (size_child hu).not_ge (nodes_size htu)

/-- Unique ordinary labels distinguish all subtree occurrences. -/
theorem nodes_nodup {t : Core} (h : t.leaves.Nodup) : t.nodes.Nodup := by
  induction t with
  | leaf x => simp [nodes]
  | mark x t ih =>
    rw [nodes_expand, Multiset.singleton_add, Multiset.nodup_cons]
    exact ⟨root_not_child_nodes _, by simpa [children] using ih h⟩
  | fork a b ha hb =>
    rw [nodes_expand, Multiset.singleton_add, Multiset.nodup_cons]
    refine ⟨root_not_child_nodes _, ?_⟩
    obtain ⟨hla, hlb, hd⟩ := Multiset.nodup_add.mp h
    simp only [children, Multiset.add_bind, Multiset.singleton_bind]
    refine Multiset.nodup_add.mpr ⟨ha hla, hb hlb, Multiset.disjoint_left.mpr ?_⟩
    intro u h₁ h₂
    exact Multiset.disjoint_left.mp hd (subtree_min h₁) (subtree_min h₂)

theorem nodes_balance (t : Core) : {t} + t.nodes.bind children = t.nodes := by
  induction t with
  | leaf a => simp [nodes, children]
  | mark x t ih =>
    simp only [nodes, Multiset.add_bind, Multiset.singleton_bind, children, ih]
  | fork a b ha hb =>
    simp only [nodes, Multiset.add_bind, Multiset.singleton_bind, children]
    rw [add_add_add_comm ({a} : Multiset Core) {b}, ha, hb]

@[simp] theorem nodes_taxa (t : Core) : t.nodes.bind taxa = t.leaves := by
  induction t <;> simp_all [nodes, taxa]

@[simp] theorem nodes_hybrids (t : Core) : t.nodes.bind hybrids = t.marks := by
  induction t <;> simp_all [nodes, hybrids]

theorem normal_nodes (t : Core) :
    t.Normal ↔ ∀ u ∈ t.nodes, ∀ x ∈ u.hybrids, ∀ c ∈ u.children, x ∉ c.marks := by
  induction t with
  | leaf a => simp [nodes, hybrids, Normal]
  | mark x t ih =>
    simp only [Normal, ih, nodes, Multiset.mem_add, Multiset.mem_singleton, or_imp,
      forall_and, forall_eq]
    simp [hybrids, children]
  | fork a b ha hb =>
    simp only [Normal, ha, hb, nodes, Multiset.mem_add, Multiset.mem_singleton, or_imp,
      forall_and, forall_eq]
    simp [hybrids]

theorem normalize_row (t : Core) :
    t.normalize.children = t.children.map normalize ∧
    t.normalize.hybrids = t.hybrids ∧ t.normalize.taxa = t.taxa := by
  cases t with
  | leaf | mark => simp [normalize, children, hybrids, taxa]
  | fork a b =>
    by_cases h : a.minLeaf < b.minLeaf <;>
      simp only [normalize, h, ↓reduceIte, children, hybrids, taxa, Multiset.map_add,
        Multiset.map_singleton, add_comm, and_self]

theorem canonical_row {a b : Core} (ha : a.Canonical) (hb : b.Canonical)
    (hc : a.children = b.children) (hh : a.hybrids = b.hybrids)
    (ht : a.taxa = b.taxa) : a = b := by
  cases a <;> cases b <;> simp only [children, hybrids, taxa] at hc hh ht
  all_goals simp_all
  case fork.fork a b c d =>
    rw [← Multiset.singleton_add, ← Multiset.singleton_add] at hc
    have hm : a ∈ ({c} + {d} : Multiset Core) := by rw [← hc]; simp
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · simpa using hc
    · rw [add_comm] at hc
      have hbc : b = c := by simpa using hc
      subst b
      exact False.elim (lt_asymm ha.1 hb.1)

end OneComponentNormal.Core
