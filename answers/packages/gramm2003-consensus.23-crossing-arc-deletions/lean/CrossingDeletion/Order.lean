module
public import CrossingDeletion.Defs
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}


theorem Valid.nd (h : Valid s) : s.pos.Nodup := h.1.nodup

theorem Valid.drop (h : Valid s) (i) : Valid (CrossingDeletion.drop s i) := by
  have sub : (s.pos.erase i).Sublist s.pos := List.erase_sublist
  exact ⟨h.1.sublist sub,fun _ _ he ha hb => h.2.1 he (sub.subset ha) (sub.subset hb),
    fun a ha b hb c hc => h.2.2 a (sub.subset ha) b (sub.subset hb) c (sub.subset hc)⟩

theorem Alignment.active (h : Alignment s t ps ka kb) (hp : p ∈ ps) :
    p.1 ∈ s.pos ∧ p.2 ∈ t.pos :=
  ⟨h.1.subset (List.mem_map_of_mem hp),h.2.1.subset (List.mem_map_of_mem hp)⟩

theorem Alignment.order (h : Alignment s t ps ka kb) (hs : Valid s) (ht : Valid t)
    (hp : p ∈ ps) (hq : q ∈ ps) :
    (p.1 < q.1 ∧ p.2 < q.2) ∨ p = q ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  have H : ps.Pairwise (fun x y => x.1 < y.1 ∧ x.2 < y.2) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    exact ⟨List.pairwise_iff_getElem.mp (List.pairwise_map.mp (hs.1.sublist h.1)) i j hi hj hlt,
      List.pairwise_iff_getElem.mp (List.pairwise_map.mp (ht.1.sublist h.2.1)) i j hi hj hlt⟩
  let R := fun (x y : Pair) => (x.1 < y.1 ∧ x.2 < y.2) ∨ x = y ∨ (y.1 < x.1 ∧ y.2 < x.2)
  exact List.Pairwise.forall_of_forall_of_flip (R := R) (fun _ _ => .inr (.inl rfl))
    (H.imp fun h => .inl h) (H.imp fun h => .inr (.inr h)) hp hq

theorem Alignment.increasing (h : Alignment s t ps ka kb) (hs : Valid s) (ht : Valid t)
    (hp : p ∈ ps) (hq : q ∈ ps) : p.1 < q.1 ↔ p.2 < q.2 := by
  rcases h.order hs ht hp hq with m|m|m
  · exact iff_of_true m.1 m.2
  · rw [m]; simp
  exact iff_of_false (not_lt_of_ge m.1.le) (not_lt_of_ge m.2.le)

theorem Alignment.inj (h : Alignment s t ps ka kb) (hs : Valid s) (ht : Valid t)
    (hp : p ∈ ps) (hq : q ∈ ps) (he : p.1 = q.1 ∨ p.2 = q.2) : p = q := by
  rcases h.order hs ht hp hq with m|m|m
  · omega
  · exact m
  omega

theorem crossing_obstruction (s t : Word) (ka kb : ℕ) (x : Conflict) (ps : List Pair)
    (hs : Valid s) (ht : Valid t) (hn : Nested t) (hx : Crosses s x)
    (hp : Alignment s t ps ka kb) :
    ∃ i ∈ x.ends, i ∉ ps.map Prod.fst := by
  by_contra! h
  have select (i) (hi : i ∈ x.ends) : ∃ u, (i,u) ∈ ps := by
    obtain ⟨⟨y,u⟩,hy,rfl⟩ := List.mem_map.mp (h i hi)
    exact ⟨u,hy⟩
  obtain ⟨a,ha⟩ := select x.a (by simp [Conflict.ends])
  obtain ⟨b,hb⟩ := select x.b (by simp [Conflict.ends])
  obtain ⟨c,hc⟩ := select x.c (by simp [Conflict.ends])
  obtain ⟨d,hd⟩ := select x.d (by simp [Conflict.ends])
  obtain ⟨_,ab,bc,cd,ac,bd⟩ := hx
  have A := hp.2.2.2.2.2
  refine hn ⟨⟨a,b,c,d⟩,?_,(hp.increasing hs ht ha hb).mp ab,
    (hp.increasing hs ht hb hc).mp bc,(hp.increasing hs ht hc hd).mp cd,
    (A _ ha _ hc).mp ac,(A _ hb _ hd).mp bd⟩
  simpa [Conflict.ends] using
    And.intro (hp.active ha).2 ⟨(hp.active hb).2,(hp.active hc).2,(hp.active hd).2⟩

end CrossingDeletion
