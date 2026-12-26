module
public import TripletWidth.Defs

public section
namespace TripletWidth
open Finset

theorem edge_count {N : Network} {X : Taxa} (legal : N.legal X) :
    N.arcs.card = N.vertices.card - 1 + (retics N).card := by
  classical
  obtain ⟨_, root, _, _, endpoints, _, degree⟩ := legal
  have countParents (v : Nat) :
      (parents N.arcs v).card = (N.arcs.filter (fun e => e.2 = v)).card := by
    unfold parents
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    exact Prod.ext eq ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have rootDegree := degree N.root root
  simp only [Prod.mk.injEq] at rootDegree
  have hRoot : (parents N.arcs N.root).card = 0 := rootDegree.1.1
  have amount (v : Nat) (inside : v ∈ N.vertices.erase N.root) :
      (parents N.arcs v).card = 1 + (if (parents N.arcs v).card = 2 then 1 else 0) := by
    obtain ⟨different, present⟩ := Finset.mem_erase.mp inside
    have deg := degree v present
    rw [ite_eq_right different] at deg
    split at deg <;> simp only [Prod.mk.injEq] at deg
    · simp [deg.1]
    · rcases deg with tr | ret
      · simp [tr.1]
      · simp [ret.1]
  have count := Finset.card_eq_sum_card_fiberwise
    (f := Prod.snd) (s := N.arcs) (t := N.vertices)
    (fun e member => (endpoints e member).2)
  simp_rw [← countParents] at count
  rw [← Finset.sum_erase_add _ _ root, hRoot, add_zero] at count
  calc
    N.arcs.card = ∑ v ∈ N.vertices.erase N.root, (parents N.arcs v).card := count
    _ = ∑ v ∈ N.vertices.erase N.root, (1 + (if (parents N.arcs v).card = 2 then 1 else 0)) :=
      Finset.sum_congr rfl amount
    _ = N.vertices.card - 1 + (retics N).card := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem root]
      congr 1
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have same :
          ((N.vertices.erase N.root).filter (fun v => (parents N.arcs v).card = 2)) =
            retics N := by
        ext v
        simp only [retics, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, member⟩, two⟩
          exact ⟨member, two⟩
        · rintro ⟨member, two⟩
          refine ⟨⟨?_, member⟩, two⟩
          rintro rfl
          omega
      rw [same]
      rfl

theorem edge_card_bound_forces_tree {N : Network} {X : Taxa} (legal : N.legal X)
    (forestBound : N.arcs.card ≤ N.vertices.card - 1) :
    ∀ v ∈ N.vertices, (parents N.arcs v).card ≤ 1 := by
  have noRetics : (retics N).card = 0 := by
    have count := edge_count legal
    omega
  intro v member
  have notTwo : (parents N.arcs v).card ≠ 2 := by
    intro two
    have inRetics : v ∈ retics N := Finset.mem_filter.mpr ⟨member, two⟩
    have positive := Finset.card_pos.mpr ⟨v, inRetics⟩
    omega
  have degree := legal.2.2.2.2.2.2 v member
  split at degree
  · simp only [Prod.mk.injEq] at degree
    omega
  · split at degree <;> simp only [Prod.mk.injEq] at degree
    · omega
    · rcases degree with tr | ret <;> omega

theorem moral_bags_cover_raw {N : Network} {D : Bags} {width : Nat}
    (decomp : D.valid N true width) : D.valid N false width := by
  obtain ⟨positive, parent, sizes, vertices, edges, connected⟩ := decomp
  refine ⟨positive, parent, sizes, vertices, ?_, connected⟩
  intro u v ⟨distinct, edge⟩
  rcases edge with forward | back | impossible
  · exact edges u v ⟨distinct, Or.inl forward⟩
  · exact edges u v ⟨distinct, Or.inr (Or.inl back)⟩
  · simp at impossible

theorem edge_requires_positive_width {N : Network} {D : Bags} {moral : Bool}
    {width u v : Nat} (decomp : D.valid N moral width) (edge : N.edge moral u v) :
    1 ≤ width := by
  obtain ⟨i, hi, hu, hv⟩ := decomp.2.2.2.2.1 u v edge
  have pairFits : ({u,v} : Taxa) ⊆ D.bag i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  have card := Finset.card_le_card pairFits
  simp [Finset.card_insert_of_notMem, edge.1] at card
  have size := (decomp.2.2.1 i hi).2
  omega

theorem nontrivial_network_requires_positive_width {N : Network} {X : Taxa}
    {D : Bags} {moral : Bool} {width : Nat} (leaves : 2 ≤ X.card)
    (legal : N.legal X) (decomp : D.valid N moral width) : 1 ≤ width := by
  obtain ⟨_, root, _, _, _, topological, degree⟩ := legal
  have deg := degree N.root root
  have leavesNe : X.card ≠ 1 := by omega
  simp [leavesNe] at deg
  have positive : 0 < (children N.arcs N.root).card := by omega
  obtain ⟨child, present⟩ := Finset.card_pos.mp positive
  obtain ⟨⟨u,v⟩, inFilter, rfl⟩ := Finset.mem_image.mp present
  obtain ⟨edge, atRoot⟩ := Finset.mem_filter.mp inFilter
  change u = N.root at atRoot
  subst u
  obtain ⟨rank, forward⟩ := topological
  have increasing := forward _ edge
  have distinct : N.root ≠ v := by
    rintro rfl
    exact lt_irrefl _ increasing
  exact edge_requires_positive_width decomp ⟨distinct, Or.inl edge⟩

end TripletWidth
