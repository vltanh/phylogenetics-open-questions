module

public import CuttableEncoding.Run
public import CuttableEncoding.Fork

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V X : Type} {K : Graph V} {l : X ↪ V} {L : ℕ} {a b v z : V} {w p : List V}

lemma run_crossing (core : CoreBinary K.Adj l) (hw : LongRun K.Adj l L w)
    (hp : SimplePath K.Adj a b p) (ha : Retained K.Adj l L a) (hb : Retained K.Adj l L b)
    (h : v ∈ Interior w) (hv : v ∈ p) : w ⊆ p := by
  have close (x y : V) (hx : x ∈ Interior w) (xp : x ∈ p) (adj : K.Adj x y) : y ∈ p := by
    have hi : x ∈ Interior p := by
      rcases interior_or_end xp with e|e|e
      · exact (ha w hw (Option.some.inj (e.symm.trans hp.1.1) ▸ hx)).elim
      · exact (hb w hw (Option.some.inj (e.symm.trans hp.1.2.1) ▸ hx)).elim
      exact e
    exact covered_neighbors hp hi (core.2.2.1 x (interior_marked hw hx)) adj
  obtain ⟨_,_,_,_,path,_,_⟩ := hw
  obtain ⟨i,ih,il,rfl⟩ := interior_iff.mp h
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  clear hx
  rcases le_total i j with hle|hle
  · induction j,hle using Nat.le_induction with
    | base => exact hv
    | succ j hle ih' =>
      exact close w[j] _ (interior_iff.mpr ⟨j,by omega,hj,rfl⟩) (ih' (by omega))
        (path.1.2.2.getElem j hj)
  · induction hle using Nat.decreasingInduction with
    | self => exact hv
    | of_succ j lt ih' =>
      exact close w[j+1] _ (interior_iff.mpr ⟨j+1,by omega,by omega,rfl⟩) (ih' (by omega))
        (K.symmetric (path.1.2.2.getElem j (by omega)))

lemma short_retained (core : CoreBinary K.Adj l) (hp : SimplePath K.Adj a b p)
    (elig : Eligible K.Adj l L a b (p.length-1)) (hv : v ∈ p) : Retained K.Adj l L v := by
  classical
  obtain ⟨ab,ha,hb,lim⟩ := elig
  intro w hw hi
  have sub := run_crossing core hw hp ha hb hi hv
  have nd : w.Nodup := by obtain ⟨_,_,_,_,path,_,_⟩ := hw; exact path.2
  have le := nd.length_le_of_subset sub
  have low := hw.1
  have perm : w.Perm p := by
    apply List.perm_of_nodup_nodup_toFinset_eq nd hp.2
    apply Finset.eq_of_subset_of_card_le
    · exact fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h))
    · rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup hp.2]
      omega
  have ends : Ends w a b := by
    have ma : a ∈ w := perm.symm.subset (List.mem_of_mem_head? hp.1.1)
    have mb : b ∈ w := perm.symm.subset (List.mem_of_getLast? hp.1.2.1)
    rcases interior_or_end ma with e|e|e <;> rcases interior_or_end mb with f|f|f
    · exact (ab (Option.some.inj (e.symm.trans f))).elim
    · exact Or.inl ⟨e,f⟩
    · exact (hb w hw f).elim
    · exact Or.inr ⟨f,e⟩
    · exact (ab (Option.some.inj (e.symm.trans f))).elim
    · exact (hb w hw f).elim
    all_goals exact (ha w hw e).elim
  exact (lim.resolve_left (by omega)).2 w hw ends (by omega)

theorem eligible_distance_in_forest {V X : Type} [Fintype V] [Fintype X]
    (K : Graph V) (label : X ↪ V) {L d : ℕ} (hL : 2 ≤ L)
    (hCore : CoreBinary K.Adj label) {a b : X}
    (hDistance : Shortest K.Adj (label a) (label b) d)
    (hEligible : Eligible K.Adj label L (label a) (label b) d) :
    Shortest (ForestAdj K.Adj label L) (label a) (label b) d := by
  obtain ⟨hr,he⟩ := (shortest_iff (G := simple K)).mp hDistance
  obtain ⟨p,hp,h⟩ := hr.exists_path_of_dist
  have path : SimplePath K.Adj (label a) (label b) p.support :=
    ⟨list_walk p,p.isPath_def.mp hp⟩
  have elig : Eligible K.Adj label L (label a) (label b) (p.support.length-1) := by
    rw [p.length_support,h,he,Nat.add_sub_cancel]
    exact hEligible
  refine ⟨⟨p.support,⟨path.1.1,path.1.2.1,?_⟩,by rw [p.length_support,h,he]⟩,?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    exact retained_edge hL (path.1.2.2.getElem i hi)
      (short_retained hCore path elig (List.getElem_mem _))
      (short_retained hCore path elig (List.getElem_mem _))
  · rintro w ⟨hw,h',hc⟩
    exact hDistance.2 w ⟨hw,h',hc.imp (fun _ _ h => h.1)⟩

lemma endpoint_tip (hL : 2 ≤ L) (core : CoreBinary K.Adj l) (h : Endpoint K.Adj l L v) :
    Tip (forest K l L) v := by
  obtain ⟨w,a,hw,ends⟩ := h
  have len : 3 ≤ w.length := le_trans (Nat.succ_le_succ hL) hw.1
  have hw0 := hw
  obtain ⟨_,hm,x,y,path,_,_⟩ := hw
  have aux : ∃ i, K.Adj v i ∧ i ∈ Interior w := by
    rcases ends with e|e
    · have hv := e.1
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hv
      have hx := path.1.2.2.getElem 0 (by omega)
      exact ⟨w[1],Option.some.inj hv ▸ hx,interior_iff.mpr ⟨1,by omega,by omega,rfl⟩⟩
    · have hv := e.2
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hv
      have hx := path.1.2.2.getElem (w.length-2) (by omega)
      simp only [show w.length-2+1=w.length-1 by omega] at hx
      exact ⟨w[w.length-2],Option.some.inj hv ▸ K.symmetric hx,
        interior_iff.mpr ⟨w.length-2,by omega,by omega,rfl⟩⟩
  have hv : v ∈ w := by
    rcases ends with e|e
    · exact List.mem_of_mem_head? e.1
    exact List.mem_of_getLast? e.2
  obtain ⟨i,hi,hin⟩ := aux
  intro j k hj hk
  have bad : ¬Retained K.Adj l L i := fun hr => hr w hw0 hin
  have ji : j ≠ i := fun e => bad (e ▸ hj.2.2.1)
  rcases degree_two (core.2.2.1 v (hm v hv)) hj.1 hi ji hk.1 with e|e
  · exact e.symm
  exact (bad (e ▸ hk.2.2.1)).elim

end CuttableEncodingProof
