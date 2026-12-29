module
public import DenseEnumeration.Homes
import all DenseEnumeration.Homes
import all DenseEnumeration.Paths
import all DenseEnumeration.Defs
public section

namespace DenseEnumeration
open Finset Relation Relation.ReflTransGen

variable {N : Network} {B X S T : Taxa} {x y z u v : Nat} {F : Arcs}

variable {P : Profile} {k : Nat} {Q : Profile}

theorem in_sn {C : Taxa} : C ∈ sn P S ↔ closed P S C := by
  classical
  simp only [sn, mem_filter, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.1,h⟩⟩

theorem cluster_sn (hw : Witness k X P Q N) (wf : WellFormed X P)
    (hs : T ⊆ S) (reach : ∀ F, N.switch F → ∀ i ∈ T, reachable F v (N.leaf i))
    (bound : ∀ i ∈ S, reachable N.arcs v (N.leaf i) → i ∈ T) : T ∈ sn P S := by
  apply in_sn.mpr
  refine ⟨hs, ?_⟩
  intro t ht sub two hm
  obtain ⟨_,three,_⟩ := wf _ ht
  obtain ⟨F,hf,d,_,no,yes⟩ := hw.2.2.1 _ ht
  have out : ∃ a ∈ t.1 ∩ T, a ≠ t.2 := by
    by_contra! h
    have le : (t.1 ∩ T).card ≤ 1 := card_le_one.mpr
      (fun a ha b hb => (h a ha).trans (h b hb).symm)
    omega
  obtain ⟨a,ha,ne⟩ := out
  obtain ⟨ha,hat⟩ := mem_inter.mp ha
  rcases ancestors_comparable hw.1 hf (reach F hf a hat) (yes a ha ne) with vd | dv
  · have all : t.1 ⊆ T := by
      intro i hi
      by_cases eq : i = t.2
      · exact eq.symm ▸ hm
      exact bound i (sub hi) (reach_mono hf.1 (ReflTransGen.trans vd (yes i hi eq)))
    rw [inter_eq_left.mpr all] at two
    omega
  exact no (ReflTransGen.trans dv (reach F hf _ hm))

theorem home_reach (h : N.legal X) (hb : N.blob B) (hr : N.root ∈ B)
    (ev : entry N B v) (f : N.switch F) (hx : x ∈ home N X B v) :
    reachable F v (N.leaf x) := by
  obtain ⟨a,p⟩ := home_mem.mp hx
  exact (home_path h hb hr f (entry_in hr ev) (entry_in hr ev)
    (leaf_mem h a) p (route_path p)).1

theorem desc_mem : x ∈ descendants N S u ↔ x ∈ S ∧ reachable N.arcs u (N.leaf x) := by
  classical
  exact mem_filter

theorem descendants_sn (hw : Witness k X P Q N) (wf : WellFormed X P)
    (hb : N.blob B) (hr : N.root ∈ B) (ev : entry N B v) (hu : u ∈ B) :
    descendants N (home N X B v) u ∈ sn P (home N X B v) := by
  by_cases h : reachable N.arcs u v
  · apply cluster_sn (v := v) hw wf (fun _ hx => (desc_mem.mp hx).1)
    · exact fun _ f _ hx => home_reach hw.1 hb hr ev f (desc_mem.mp hx).1
    exact fun _ hx _ => desc_mem.mpr ⟨hx,ReflTransGen.trans h (route_path (home_mem.mp hx).2)⟩
  apply cluster_sn (v := u) hw wf (fun _ hx => (desc_mem.mp hx).1)
  · intro F f i hi
    obtain ⟨a,b⟩ := desc_mem.mp hi
    obtain ⟨xi,p⟩ := home_mem.mp a
    exact ((home_path hw.1 hb hr f (entry_in hr ev) hu (leaf_mem hw.1 xi) p b).2.resolve_left h).2
  exact fun _ hx q => desc_mem.mpr ⟨hx,q⟩

theorem side_for_profile (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (wf : WellFormed X P)
    (hb : N.blob B ∧ N.root ∈ B) (v u w : Nat) (hv : v = N.root ∨ v ∈ retics N B)
    (hu : u ∈ B) (he : w ∈ B) (huw : reachable N.arcs u w) :
    let H := home N X B v
    descendants N H u \ descendants N H w ∈ differences P H := by
  classical
  let H := home N X B v
  have a := descendants_sn hw wf hb.1 hb.2 hv hu
  have b := descendants_sn hw wf hb.1 hb.2 hv he
  have sub : descendants N H w ⊆ descendants N H u := fun _ hx =>
    desc_mem.mpr ⟨(desc_mem.mp hx).1, ReflTransGen.trans huw (desc_mem.mp hx).2⟩
  exact mem_image.mpr ⟨(_, _),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,sub⟩,rfl⟩

theorem retic_ne_root (h : N.legal X) (a : u ∈ retics N B) : u ≠ N.root := by
  intro e
  subst u
  have c := (mem_filter.mp a).2
  rw [root_parents h] at c
  contradiction

theorem reach_into_root (h : N.legal X) (p : reachable N.arcs u N.root) :
    u = N.root := by
  rcases cases_tail p with e | ⟨i,_,e⟩
  · exact e.symm
  exact (is_not_root h e rfl).elim

private theorem select_homes (hw : Witness k X P Q N) (wf : WellFormed X P)
    (hb : N.blob B) (hr : N.root ∈ B) (o : List Nat) (nd : o.Nodup)
    (ret : ∀ i ∈ o, i ∈ retics N B)
    (top : ∀ i ∈ o, ∀ j ∈ o, i ≠ j → reachable N.arcs i j → o.idxOf j < o.idxOf i)
    (cover : ∀ x, x ∈ S ↔ ∃ i, (i = N.root ∨ i ∈ o) ∧ x ∈ home N X B i) :
    o.map (home N X B) ++ [home N X B N.root] ∈ homeChoices P o.length S := by
  classical
  induction o generalizing S with
  | nil =>
    have eq : S = home N X B N.root := by
      ext i
      simp [cover i]
    simp [homeChoices,eq]
  | cons i o ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have ret' : ∀ j ∈ o, j ∈ retics N B := fun j hj => ret j (List.mem_cons_of_mem i hj)
    have nei : ∀ j ∈ o, i ≠ j := by
      rintro j hj rfl
      contradiction
    have top' : ∀ u ∈ o, ∀ v ∈ o, u ≠ v → reachable N.arcs u v → o.idxOf v < o.idxOf u := by
      intro u hu v hv ne p
      have r := top u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv) ne p
      rwa [List.idxOf_cons_ne o (nei v hv), List.idxOf_cons_ne o (nei u hu),
        Nat.succ_lt_succ_iff] at r
    have ri := ret i List.mem_cons_self
    have ei : entry N B i := .inr ri
    have sub : home N X B i ⊆ S := fun x hx =>
      (cover x).mpr ⟨i,.inr List.mem_cons_self,hx⟩
    have closedHome : home N X B i ∈ sn P S := by
      apply cluster_sn (v := i) hw wf sub (fun _ f _ hx => home_reach hw.1 hb hr ei f hx)
      intro x hx p
      obtain ⟨j,ej,ax⟩ := (cover x).mp hx
      have q := entry_above hw.1 hb hr (show entry N B j from ej.imp_right (ret j)) ei ax p
      rcases ej with rfl | mem
      · exact (retic_ne_root hw.1 ri (reach_into_root hw.1 q)).elim
      by_cases e : i = j
      · exact e.symm ▸ ax
      have r := top i List.mem_cons_self j mem e q
      rw [List.idxOf_cons_self] at r
      exact (Nat.not_lt_zero _ r).elim
    have rem : ∀ x, x ∈ S \ home N X B i ↔ ∃ j, (j = N.root ∨ j ∈ o) ∧ x ∈ home N X B j := by
      intro x
      rw [mem_sdiff,cover]
      constructor
      · rintro ⟨⟨j,hj,hx⟩,hn⟩
        refine ⟨j,?_,hx⟩
        rcases hj with a | a
        · exact .inl a
        rcases List.mem_cons.mp a with rfl | a
        · contradiction
        exact .inr a
      rintro ⟨j,hj,hx⟩
      refine ⟨⟨j,hj.imp_right (List.mem_cons_of_mem _),hx⟩,fun hi => ?_⟩
      have e := home_unique hw.1 hb hr ei (show entry N B j from hj.imp_right (ret' j)) hi hx
      exact hj.elim (fun a => retic_ne_root hw.1 ri (e.trans a)) (fun a => nei j a e)
    have q := ih nd' ret' top' rem
    simp only [List.length_cons, homeChoices] at q ⊢
    exact mem_biUnion.mpr ⟨_,closedHome,mem_image.mpr ⟨_,q,rfl⟩⟩

theorem homes_for_profile (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (wf : WellFormed X P)
    (hb : N.blob B ∧ N.root ∈ B) (order : List Nat) (ho : reverseOrder N B order) :
    order.map (home N X B) ++ [home N X B N.root] ∈ homeChoices P order.length X := by
  have ret : ∀ i, i ∈ order ↔ i ∈ retics N B := by
    intro i
    rw [← ho.2.1, List.mem_toFinset]
  apply select_homes hw wf hb.1 hb.2 order ho.1 (fun i => (ret i).mp) ho.2.2
  intro x
  constructor
  · intro hx
    obtain ⟨i,e,a⟩ := home_cover (B := B) hw.1 hx
    exact ⟨i,e.imp_right (ret i).mpr,a⟩
  rintro ⟨i,_,hi⟩
  exact (home_mem.mp hi).1

theorem home_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (_hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (order : List Nat) (ho : reverseOrder N B order) :
    order.map (home N X B) ++ [home N X B N.root] ∈ homeChoices P order.length X := by
  exact homes_for_profile X B P Q N k hw hd.1 hb order ho

theorem side_localization (X B : Taxa) (P Q : Profile) (N : Network) (k : Nat)
    (hw : Witness k X P Q N) (hd : dense X P) (_hr : Reduced N)
    (hb : N.blob B ∧ N.root ∈ B) (v u w : Nat) (hv : v = N.root ∨ v ∈ retics N B)
    (hu : u ∈ B) (he : w ∈ B) (huw : reachable N.arcs u w) :
    let H := home N X B v
    descendants N H u \ descendants N H w ∈ differences P H := by
  exact side_for_profile X B P Q N k hw hd.1 hb v u w hv hu he huw

end DenseEnumeration
