module

public import EditRadius.Gaps
public import EditRadius.Span

@[expose] public noncomputable section

namespace EditRadius

open Finset

def coupled (W : Word) (r : ℕ) (z : List Event) (v : List Duo) :=
  (∀ d ∈ v, Visible W r z d ∧ sameMark W r d) ∧ v.Pairwise (follows W r)

theorem pair_up {W : Word} {A : Finset ℕ} {r : ℕ} {s t z : List Event}
    (hs : legal W.length A 0 s) (ht : legal W.length A 0 t) (sz : s.length ≤ r)
    (profile_eq : profile (partitionGrid W r) r W none s = profile (partitionGrid W r) r W none t)
    (keys : traceKeys (partitionGrid W r) 0 s ∩ query (partitionGrid W r) r z ⊆
      traceKeys (partitionGrid W r) 0 t) :
    ∃ v : List Duo, v.map Prod.fst = s ∧ v.map Prod.snd = t ∧ coupled W r z v := by
  suffices aux : ∀ (s t : List Event) (prev : Option Duo) (j : ℕ),
      legal W.length A (prev.elim 0 fun d => advance d.1) s →
      legal W.length A (prev.elim 0 fun d => advance d.2) t →
      j+s.length ≤ r →
      profile (partitionGrid W r) r W (prev.map Prod.fst) s =
        profile (partitionGrid W r) r W (prev.map Prod.snd) t →
      traceKeys (partitionGrid W r) j s ∩ query (partitionGrid W r) r z ⊆
        traceKeys (partitionGrid W r) j t →
      ∃ v : List Duo, v.map Prod.fst = s ∧ v.map Prod.snd = t ∧ coupled W r z v ∧
        ∀ c ∈ prev, ∀ d ∈ v, follows W r c d by
    obtain ⟨v,h1,h2,h3,_⟩ := aux s t none 0 hs ht (by simpa using sz) profile_eq keys
    exact ⟨v,h1,h2,h3⟩
  intro u
  induction u with
  | nil =>
    intro v p j _ _ _ hp _
    cases v with
    | nil => exact ⟨[],by simp [coupled]⟩
    | cons => simp [profile] at hp
  | cons e u ih =>
    intro v p j hu hv size hp key
    cases v with
    | nil => simp [profile] at hp
    | cons f v =>
      rw [profile, profile, List.cons.injEq] at hp
      rw [legal] at hu hv
      rw [List.length_cons] at size
      obtain ⟨first,tail⟩ := key_head key
      obtain ⟨w,h1,h2,base,links⟩ := ih v (some (e,f)) (j+1) hu.2 hv.2 (by omega) hp.2 tail
      have lt := links (e,f) rfl
      have good := view_label (show j < r by omega) first
      refine ⟨(e,f)::w,by simp [h1],by simp [h2],⟨?_, List.pairwise_cons.mpr ⟨lt,base.2⟩⟩,?_⟩
      · exact List.forall_mem_cons.mpr ⟨⟨good,_,_,hp.1⟩,base.1⟩
      · intro c hc
        rw [show p = some c from hc] at hu hv hp
        have h1' : c.1.pos ≤ e.pos := (Nat.le_add_right _ _).trans hu.1.1
        have h2' : c.2.pos ≤ f.pos := (Nat.le_add_right _ _).trans hv.1.1
        have prev := gap_read (c:=c) (d:=(e,f)) h1' h2' hp.1
        exact List.forall_mem_cons.mpr ⟨prev,fun d hd => gap_trans prev (lt d hd)⟩

end EditRadius
