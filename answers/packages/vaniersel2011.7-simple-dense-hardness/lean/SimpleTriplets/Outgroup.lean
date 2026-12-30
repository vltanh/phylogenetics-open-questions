module

public import SimpleTriplets.Substitute
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

theorem Tree.root_mem (a : Tree) : a.labels ∈ a.clades := by cases a <;> simp [clades,labels]

theorem Tree.out_labels (x : ℕ) (a : Tree) : (a.out x).labels = insert x a.labels := by
  simp [out,labels]

theorem Tree.out_valid (ha : a.valid) (hx : x ∉ a.labels) : (a.out x).valid := by
  simp [out,valid,labels,ha,hx]

theorem Tree.aug_labels (hz : z ∈ a.labels) : (a.augment x z).labels = insert x a.labels := by
  unfold augment
  rw [graft_labels hz (by simp [out_labels,labels])]
  ext u
  simp only [out_labels,labels,mem_union,mem_insert,mem_singleton]
  grind

theorem Tree.aug_valid (ha : a.valid) (hx : x ∉ a.labels) (hz : z ∈ a.labels) :
    (a.augment x z).valid := by
  have ne : x ≠ z := fun e => hx (e ▸ hz)
  refine graft_valid ha (out_valid (by trivial) (by simpa [labels])) ?_ (by simp [out,labels])
  intro u hu hv
  simp only [out_labels,labels,mem_insert,mem_singleton] at hv
  exact hv.resolve_left (fun e => hx (e ▸ hu))

theorem trace_full (hC : C.Nonempty) : Trace a a.labels C ↔ C ∈ a.clades := by
  constructor
  · rintro ⟨D,hD,rfl⟩
    rwa [inter_eq_left.mpr (Tree.clade_sub hD)]
  exact fun h => ⟨C,h,inter_eq_left.mpr (Tree.clade_sub h)⟩

theorem trace_out (hC : C.Nonempty) (hn : x ∉ X) : Trace (a.out x) X C ↔ Trace a X C := by
  constructor
  · rintro ⟨D,hD,rfl⟩
    simp only [Tree.out,Tree.clades,mem_insert,mem_union,mem_singleton] at hD
    rcases hD with rfl|rfl|hD
    · refine ⟨_,a.root_mem,?_⟩
      ext w; simp only [mem_inter,mem_union,Tree.labels,mem_singleton]; grind
    · obtain ⟨u,hu⟩ := hC
      obtain ⟨h1,h2⟩ := mem_inter.mp hu
      exact (hn (mem_singleton.mp h1 ▸ h2)).elim
    exact ⟨_,hD,rfl⟩
  rintro ⟨D,hD,rfl⟩
  exact ⟨_,mem_insert_of_mem (mem_union_right _ hD),rfl⟩

theorem trace_aug (hC : C.Nonempty) (hn : x ∉ X) (hx : x ∉ a.labels) (hz : z ∈ a.labels) :
    Trace (a.augment x z) X C ↔ Trace a X C := by
  constructor
  · rintro ⟨D,hD,rfl⟩
    rcases Tree.graft_source (by simp [Tree.out_labels,Tree.labels]) hD with h|⟨h,_⟩|⟨B,h,hzB,rfl⟩
    · have h' := (trace_out (a := Tree.leaf z) hC hn).mp ⟨D,h,rfl⟩
      obtain ⟨E,hE,eq⟩ := h'
      simp [Tree.clades] at hE
      subst E
      exact ⟨_,Tree.singleton_mem hz,eq⟩
    · exact ⟨_,h,rfl⟩
    refine ⟨_,h,?_⟩
    ext w
    simp only [mem_inter,mem_union,Tree.out_labels,Tree.labels,mem_insert,mem_singleton]
    grind
  rintro ⟨D,hD,rfl⟩
  exact Tree.graft_project hD hx X hn

theorem out_cherry (h : Trace (a.out x) X C) (inside : X ⊆ (a.out x).labels)
    (hn : 3 ≤ X.card) (two : C.card = 2) (fresh : x ∉ a.labels) : x ∉ C := by
  rintro hx
  obtain ⟨D,hd,rfl⟩ := h
  simp only [Tree.out,Tree.clades,mem_insert,mem_union,mem_singleton] at hd
  rcases hd with rfl|rfl|hd
  · have e := inter_eq_right.mpr inside
    change ((a.out x).labels ∩ X).card = 2 at two
    rw [e] at two
    omega
  · have le := card_le_card (inter_subset_left (s₁ := ({x} : Taxa)) (s₂ := X))
    rw [card_singleton] at le
    omega
  exact fresh (Tree.clade_sub hd (mem_inter.mp hx).1)

theorem Trace.shrink {Y : Taxa} (h : Trace a X C) (sub : Y ⊆ X) (inc : C ⊆ Y) :
    Trace a Y C := by
  obtain ⟨D,hD,rfl⟩ := h
  refine ⟨D,hD,Subset.antisymm (inter_subset_inter Subset.rfl sub)
    (subset_inter inter_subset_left inc)⟩

variable {s : Cost}

theorem separated_outgroups (law : CostLaws s) (x y : ℕ) (a b : Tree)
    (p : Pair (a.out x) (b.out y)) (hx : x ∉ a.labels) (hy : y ∉ b.labels) (ne : x ≠ y)
    (S : Taxa) (nx : x ∉ S) (ny : y ∉ S) (sub : S ⊆ (a.out x).labels)
    (neS : S.Nonempty) :
    s (a.out x) (b.out y) S + 1 ≤ s (a.out x) (b.out y) (insert x (insert y S)) := by
  let U := a.out x
  let V := b.out y
  let T := insert x (insert y S)
  have Y : y ∈ U.labels := by rw [p.eq,Tree.out_labels]; simp
  have ht : T ⊆ U.labels :=
    insert_subset_iff.mpr ⟨by simp [U,Tree.out_labels],insert_subset_iff.mpr ⟨Y,sub⟩⟩
  have positive := card_pos.mpr neS
  have size : T.card = S.card + 1 + 1 := by
    simp [T,ne,nx,ny]
  obtain ⟨w,hw,step⟩ := law.prune p ht (by omega)
  have only : Free U V T w → w ∈ S ∧ Free U V S w := by
    rintro ⟨C,two,wC,tl,tr⟩
    have ex := out_cherry tl ht (by omega) two hx
    have ey := out_cherry tr (p.eq ▸ ht) (by omega) two hy
    have cs : C ⊆ S := by
      intro u hu
      have incl : C ⊆ T := by obtain ⟨D,_,rfl⟩ := tl; exact inter_subset_right
      have h := incl hu
      simp only [T,mem_insert] at h
      grind
    have st : S ⊆ T := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    exact ⟨cs wC,C,two,wC,tl.shrink st cs,tr.shrink st cs⟩
  by_cases ws : w ∈ S
  · have E : T.erase w = insert x (insert y (S.erase w)) := by
      ext u
      simp only [mem_erase,T,mem_insert]; grind
    by_cases small : S.card ≤ 1
    · have paid : s U V (T.erase w) + 1 ≤ s U V T := by
        rcases step with h|h
        · obtain ⟨_,C,hc,_,⟨D,_,rfl⟩,_⟩ := only h.1
          have := card_le_card (inter_subset_right (s₁:=D) (s₂:=S))
          omega
        exact h
      have one : S.card = 1 := by omega
      have zero : s U V S = 0 := by
        exact law.unit p sub one
      exact le_trans (Nat.add_le_add_right (by exact zero.le.trans (Nat.zero_le _)) 1) paid
    have ns : (S.erase w).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem ws]
      omega
    have ih := separated_outgroups law x y a b p hx hy ne (S.erase w)
      (fun h => nx (mem_of_mem_erase h)) (fun h => ny (mem_of_mem_erase h))
      ((erase_subset _ _).trans sub) ns
    rw [← E] at ih
    rcases step with ⟨free,eq⟩|paid
    · rw [eq,← law.cherry p sub (only free).2]
      exact ih
    have le := law.lift p sub (by omega) _ ws
    exact (Nat.add_le_add_right (le.trans ih) 1).trans paid
  have st : S ⊆ T.erase w := by
    intro u hu
    exact mem_erase.mpr ⟨fun e => ws (e ▸ hu),by simp [T,hu]⟩
  have mono := law.mono p neS st ((erase_subset _ _).trans ht)
  rcases step with ⟨free,_⟩|paid
  · exact (ws (only free).1).elim
  exact (Nat.add_le_add_right mono 1).trans paid
termination_by S.card
decreasing_by exact card_erase_lt_of_mem ws

end SimpleTriplets
