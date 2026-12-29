module

public import SimpleTriplets.CellDefs
public import SimpleTriplets.Outgroup
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

variable {S A B D E U V W : Taxa} {H : Finset Taxa}

theorem split_witness (h : a.valid) (sub : S ⊆ a.labels) (n : 2 ≤ S.card)
    (miss : S ∉ a.clades) :
    ∃ D ∈ a.clades, ∃ E ∈ a.clades, Disjoint D E ∧ Division S (S ∩ D) (S ∩ E) ∧
      ∃ z ∈ D, z ∉ S := by
  induction a with
  | leaf u =>
    have := card_le_card sub
    rw [Tree.labels,card_singleton] at this
    omega
  | fork a b ia ib =>
    rw [Tree.valid] at h
    rw [Tree.labels] at sub
    rw [Tree.clades] at miss
    by_cases l : S ⊆ a.labels
    · obtain ⟨D,hd,E,he,dp,k,g⟩ := ia h.1 l
        (fun eq => miss (mem_insert_of_mem (mem_union_left _ eq)))
      exact ⟨D,mem_insert_of_mem (mem_union_left _ hd),
        E,mem_insert_of_mem (mem_union_left _ he),dp,k,g⟩
    by_cases r : S ⊆ b.labels
    · obtain ⟨D,hd,E,he,dp,k,g⟩ := ib h.2.1 r
        (fun eq => miss (mem_insert_of_mem (mem_union_right _ eq)))
      exact ⟨D,mem_insert_of_mem (mem_union_right _ hd),
        E,mem_insert_of_mem (mem_union_right _ he),dp,k,g⟩
    obtain ⟨x,hx,hxb⟩ := not_subset.mp r
    obtain ⟨y,hy,hya⟩ := not_subset.mp l
    have nl : (S ∩ a.labels).Nonempty :=
      ⟨x,mem_inter.mpr ⟨hx,(mem_union.mp (sub hx)).resolve_right hxb⟩⟩
    have nr : (S ∩ b.labels).Nonempty :=
      ⟨y,mem_inter.mpr ⟨hy,(mem_union.mp (sub hy)).resolve_left hya⟩⟩
    have e : S ∩ a.labels ∪ S ∩ b.labels = S := by
      rw [← inter_union_distrib_left,inter_eq_left.mpr sub]
    have prop : S ⊂ a.labels ∪ b.labels :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => miss (mem_insert.mpr (Or.inl eq))⟩
    obtain ⟨z,hz,ne⟩ := (ssubset_iff_of_subset sub).mp prop
    have dp := h.2.2.mono (inter_subset_right (s₁:=S)) (inter_subset_right (s₁:=S))
    rcases mem_union.mp hz with hl|hr
    · exact ⟨_,mem_insert_of_mem (mem_union_left _ a.root_mem),
        _,mem_insert_of_mem (mem_union_right _ b.root_mem),h.2.2,⟨nl,nr,dp,e⟩,z,hl,ne⟩
    exact ⟨_,mem_insert_of_mem (mem_union_right _ b.root_mem),
      _,mem_insert_of_mem (mem_union_left _ a.root_mem),h.2.2.symm,
      ⟨nr,nl,dp.symm,(union_comm _ _).trans e⟩,z,hr,ne⟩

theorem ClosedBy.of_mem (h : S ∈ H) : ClosedBy H S := fun _ hu => ⟨S,h,Subset.rfl,hu⟩

theorem ClosedBy.shrink (cl : ClosedBy H S) (d : D ∈ H) : ClosedBy H (S ∩ D) := by
  intro z h
  by_cases hz : z ∈ S
  · exact ⟨D,d,inter_subset_right,fun g => h (mem_inter.mpr ⟨hz,g⟩)⟩
  obtain ⟨E,hE,sub,ne⟩ := cl z hz
  exact ⟨_,hE,inter_subset_left.trans sub,ne⟩

theorem discordant (hx : x ∈ a.labels) (hy : y ∈ a.labels) (hz : z ∈ a.labels)
    (e : E ∈ a.clades ∪ b.clades) (l : x ∈ E) (r : y ∈ E) (ex : z ∉ E)
    (d : D ∈ a.clades ∪ b.clades) (u : x ∈ D) (v : z ∈ D) (ey : y ∉ D) :
    ({x,y,z} : Taxa) ∈ ambiguous a.labels (Data a b) := by
  have xy : x ≠ y := fun eq => ey (eq ▸ u)
  have xz : x ≠ z := fun eq => ex (eq ▸ l)
  have yz : y ≠ z := fun eq => ex (eq ▸ r)
  let t : Taxa := {x,y,z}
  have tree : t ⊆ a.labels := by simp [t,insert_subset_iff,hx,hy,hz]
  have size : t.card = 3 := by simp [t,xy,xz,yz]
  have ma : (t,z) ∈ Data a b := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_powerset.mpr tree,hz⟩,size,by simp [t],E,e,ex,?_⟩
    intro q h
    simp only [t,mem_erase,mem_insert,mem_singleton] at h
    grind
  have mb : (t,y) ∈ Data a b := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_powerset.mpr tree,hy⟩,size,by simp [t],D,d,ey,?_⟩
    intro q h
    simp only [t,mem_erase,mem_insert,mem_singleton] at h
    grind
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨tree,size⟩,
    y,by simp,z,by simp,yz,mb,ma⟩

theorem split_union (p : Pair a b) (pr : NoSharedCluster a b) (sub : S ⊂ a.labels)
    (n : 2 ≤ S.card) : ∃ D ∈ a.clades ∪ b.clades, ∃ E ∈ a.clades ∪ b.clades,
      Disjoint D E ∧ Division S (S ∩ D) (S ∩ E) ∧ ∃ z ∈ D, z ∉ S := by
  by_cases ha : S ∈ a.clades
  · have miss : S ∉ b.clades := fun hb => by
      have hs := (pr S (mem_inter.mpr ⟨ha,hb⟩)).resolve_right (ne_of_ssubset sub)
      omega
    obtain ⟨D,hd,E,he,dp,r,g⟩ := split_witness p.right (p.eq ▸ sub.1) n miss
    exact ⟨_,mem_union_right _ hd,_,mem_union_right _ he,dp,r,g⟩
  obtain ⟨D,hd,E,he,dp,r,g⟩ := split_witness p.left sub.1 n ha
  exact ⟨_,mem_union_left _ hd,_,mem_union_left _ he,dp,r,g⟩

theorem clade_sub_union (p : Pair a b) (hD : D ∈ a.clades ∪ b.clades) : D ⊆ a.labels := by
  rcases mem_union.mp hD with h|h
  · exact Tree.clade_sub h
  rw [p.eq]
  exact Tree.clade_sub h

theorem split_across (p : Pair a b) (cl : ClosedBy (a.clades ∪ b.clades) S)
    (sub : S ⊆ a.labels) (hd : D ∈ a.clades ∪ b.clades)
    (dp : Disjoint D E) (hz : z ∈ D) (ne : z ∉ S) :
    Across (ambiguous a.labels (Data a b)) (S ∩ D) (S ∩ E) {z} := by
  intro x hx y hy w hw
  obtain rfl := mem_singleton.mp hw
  obtain ⟨P,hP,i,ex⟩ := cl _ ne
  obtain ⟨xs,xd⟩ := mem_inter.mp hx
  obtain ⟨ys,ye⟩ := mem_inter.mp hy
  exact discordant (sub xs) (sub ys) (clade_sub_union p hd hz) hP (i xs) (i ys)
    ex hd xd hz (disjoint_right.mp dp ye)

end SimpleTriplets
