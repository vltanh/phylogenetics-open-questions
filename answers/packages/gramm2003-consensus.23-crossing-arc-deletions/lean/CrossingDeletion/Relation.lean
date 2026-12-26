module
public import CrossingDeletion.Mixed
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}


variable {E : Finset Pair} {a b : List ℕ}

def Chain (E : Finset Pair) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p.1 < q.1 ↔ p.2 < q.2

structure Realizes (s t : Word) (E : Finset Pair) (ka kb : ℕ) : Prop where
  active : ∀ p ∈ E, p.1 ∈ s.pos ∧ p.2 ∈ t.pos
  order : Chain E
  left : s.pos.length ≤ E.card + ka
  right : t.pos.length ≤ E.card + kb
  letters : ∀ p ∈ E, s.letter p.1 = t.letter p.2
  arcs : ∀ p ∈ E, ∀ q ∈ E, s.arc p.1 q.1 ↔ t.arc p.2 q.2

theorem Chain.inj (h : Chain E) (hp : p ∈ E) (hq : q ∈ E)
    (he : p.1 = q.1 ∨ p.2 = q.2) : p = q := by
  have := h p hp q hq
  have := h q hq p hp
  exact Prod.ext (by omega) (by omega)

theorem Chain.first (h : Chain E) : Set.InjOn Prod.fst (E : Set Pair) :=
  fun _ hp _ hq he => h.inj hp hq (.inl he)

theorem Chain.second (h : Chain E) : Set.InjOn Prod.snd (E : Set Pair) :=
  fun _ hp _ hq he => h.inj hp hq (.inr he)

theorem Alignment.rel (hs : Valid s) (ht : Valid t) (h : Alignment s t ps ka kb) :
    Realizes s t ps.toFinset ka kb := by
  have hnd := (hs.nd.sublist h.1).of_map Prod.fst
  have l := h.2.2.1
  have r := h.2.2.2.1
  rw [← List.toFinset_card_of_nodup hnd] at l r
  exact ⟨fun _ hp => h.active (List.mem_toFinset.mp hp),fun _ hp _ hq =>
    h.increasing hs ht (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq),l,
    r,fun p hp => h.2.2.2.2.1 p (List.mem_toFinset.mp hp),fun p hp q hq =>
    h.2.2.2.2.2 p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq)⟩

theorem sorted_sub (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (h : a ⊆ b) :
    a.Sublist b := by
  have sub := List.filter_sublist (p := fun x => decide (x ∈ a)) (l := b)
  have eq := ha.eq_of_mem_iff (hb.sublist sub) (fun x => by
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx => ⟨h hx,hx⟩,And.right⟩)
  exact eq.symm ▸ sub

theorem Chain.enumerate (h : Chain E) :
    ∃ ps : List Pair, ps.toFinset = E ∧ ps.Nodup ∧
      ps.Pairwise (fun x y => x.1 < y.1 ∧ x.2 < y.2) := by
  let le := fun (x y : Pair) => decide (x.1 ≤ y.1)
  let ps := E.toList.mergeSort le
  have hp := List.mergeSort_perm E.toList le
  have eq : ps.toFinset = E := by
    ext x
    rw [List.mem_toFinset,hp.mem_iff,mem_toList]
  have nd : ps.Nodup := hp.nodup_iff.mpr E.nodup_toList
  have sorted : ps.Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort (by simp [le]; omega) (by simp [le]; omega) _
  refine ⟨ps,eq,nd,?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  have a := List.pairwise_iff_getElem.mp sorted i j hi hj lt
  have ne := List.pairwise_iff_getElem.mp nd i j hi hj lt
  have hx : ps[i] ∈ E := by rw [← eq,List.mem_toFinset]; exact List.getElem_mem hi
  have hy : ps[j] ∈ E := by rw [← eq,List.mem_toFinset]; exact List.getElem_mem hj
  have v : ps[i].1 < ps[j].1 := lt_of_le_of_ne (of_decide_eq_true a)
    (fun e => ne (h.inj hx hy (.inl e)))
  exact ⟨v,(h _ hx _ hy).mp v⟩

theorem Realizes.list (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t) :
    ∃ ps : List Pair, ps.toFinset = E ∧ Alignment s t ps ka kb := by
  obtain ⟨ps,rfl,nd,ord⟩ := h.order.enumerate
  have act (p) (hp : p ∈ ps) := h.active p (List.mem_toFinset.mpr hp)
  refine ⟨ps,rfl,sorted_sub (List.pairwise_map.mpr (ord.imp fun z => z.1)) hs.1 ?_,
    sorted_sub (List.pairwise_map.mpr (ord.imp fun z => z.2)) ht.1 ?_,?_,?_,
    fun p hp => h.letters p (List.mem_toFinset.mpr hp),fun p hp q hq =>
    h.arcs p (List.mem_toFinset.mpr hp) q (List.mem_toFinset.mpr hq)⟩
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact (act _ hp).1
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact (act _ hp).2
  · simpa only [List.toFinset_card_of_nodup nd] using h.left
  · simpa only [List.toFinset_card_of_nodup nd] using h.right

theorem Realizes.feasible (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t) :
    Feasible s t ka kb := by
  obtain ⟨ps,_,hp⟩ := h.list hs ht
  exact ⟨ps,hp⟩

end CrossingDeletion
