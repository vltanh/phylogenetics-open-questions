module
public import CrossingDeletion.Select
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


theorem cover_reduction (oracle : Oracle)
    (base : ∀ a b k l, Valid a → Valid b → Nested a → Nested b →
      (oracle a b k l ↔ Feasible a b k l))
    (s t : Word) (ka kb : ℕ) (edges : List Pair)
    (hs : Valid s) (ht : Valid t) (hc : Cover t edges) :
    Feasible s t ka kb ↔ ∃ picks : List (Pair × Choice),
      picks.map Prod.fst = edges ∧ Specification s t ka kb picks ∧
      Reduced oracle s t ka kb picks := by
  have test (z : List (Pair × Choice)) (h : Cover t (z.map Prod.fst)) :
      mixed oracle (offsetRight t z (ka+kb)) (kb-(dropped z).length) ka
        (offsetLeft s z (ka+kb)) ↔
      Feasible (offsetLeft s z (ka+kb)) (offsetRight t z (ka+kb)) ka (kb-(dropped z).length) :=
    mixed_correct oracle base _ _ _ _ ((hs.without _).expand _ _) ((ht.rest _).expand _ _)
      ((h.2.2.after (ht.without _) _).expand _ _)
  constructor
  · rintro ⟨ps,hp⟩
    have a := hp.rel hs ht
    obtain ⟨z,rfl,sp,all,miss⟩ := a.select hs ht hc
    obtain ⟨n,g⟩ := a.compile hs ht hc sp all miss
    exact ⟨z,rfl,sp,fun p ep q eq ne => ⟨fun he => ne
      (a.order.inj (all _ ep) (all _ eq) (.inl he)),a.order _ (all _ ep) _ (all _ eq)⟩,
      n,(test z hc).mpr g⟩
  rintro ⟨z,rfl,sp,ord,n,m⟩
  obtain ⟨ps,hp⟩ := (test z hc).mp m
  have a := hp.rel ((hs.without _).expand _ _) ((ht.rest _).expand _ _)
  have h : Chain (pins z).toFinset := by
    intro p ep q eq
    by_cases e : p = q
    · subst q; simp
    exact (ord p (List.mem_toFinset.mp ep) q (List.mem_toFinset.mp eq) e).2
  exact (a.collapse hs ht hc sp h n).feasible hs ht

end CrossingDeletion
