module
public import CrossingDeletion.ShrinkRuns
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


def follows (E : Finset Pair) (e : Pair) : Choice → Prop
  | .dropLeft => e.1 ∉ E.image Prod.snd
  | .dropRight => e.2 ∉ E.image Prod.snd
  | .keep i j => (i,e.1) ∈ E ∧ (j,e.2) ∈ E

theorem Realizes.propose (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (e : Pair) (a : edgeAt t e) : ∃ c ∈ Choices s t ka kb e, follows E e c := by
  by_cases l : e.1 ∈ E.image Prod.snd
  · by_cases r : e.2 ∈ E.image Prod.snd
    · obtain ⟨p,hp,pl⟩ := mem_image.mp l
      obtain ⟨q,hq,qr⟩ := mem_image.mp r
      have c : (p.1,e.1) ∈ E := by rw [← pl]; exact hp
      have d : (q.1,e.2) ∈ E := by rw [← qr]; exact hq
      refine ⟨.keep p.1 q.1,keep_iff.mpr ⟨(h.active _ c).1,(h.active _ d).1,
        (h.arcs _ c _ d).mpr a.2.2,h.letters _ c,h.letters _ d,
        h.displacement hs ht c,h.displacement hs ht d⟩,c,d⟩
    exact ⟨.dropRight,by simp [Choices],r⟩
  exact ⟨.dropLeft,by simp [Choices],l⟩

theorem Realizes.select (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (hc : Cover t es) : ∃ pss, pss.map Prod.fst = es ∧ Specification s t ka kb pss ∧
    (∀ p ∈ pins pss, p ∈ E) ∧ ∀ p ∈ E, p.2 ∉ dropped pss := by
  have one (e : {e // e ∈ es}) := h.propose hs ht e.val (hc.2.1 _ e.property)
  choose f hf using one
  let L := es.attach.map fun e => (e.val,f e)
  have u (z : Pair × Choice) (hz : z ∈ L) :
      z.2 ∈ Choices s t ka kb z.1 ∧ follows E z.1 z.2 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
    exact hf e
  refine ⟨L,by unfold L; rw [List.map_map]; exact List.attach_map_subtype_val es,fun z hz => (u _ hz).1,?_,?_⟩
  · intro p hp
    obtain ⟨e,i,j,g,rfl|rfl⟩ := pins_iff.mp hp
    · exact (u _ g).2.1
    exact (u _ g).2.2
  intro p hp hd
  obtain ⟨⟨e,c⟩,g,v⟩ := dropped_iff.mp hd
  have a := (u _ g).2
  have b := mem_image_of_mem Prod.snd hp
  cases c <;> simp only [follows,omitAt,Option.some.injEq] at *
  · exact a (v.symm ▸ b)
  · exact a (v.symm ▸ b)
  contradiction

theorem Realizes.compile (h : Realizes s t E ka kb) (hs : Valid s) (ht : Valid t)
    (hc : Cover t (pss.map Prod.fst)) (sp : Specification s t ka kb pss)
    (all : ∀ p ∈ pins pss, p ∈ E) (miss : ∀ p ∈ E, p.2 ∉ dropped pss) :
    (dropped pss).length ≤ kb ∧ Feasible (offsetLeft s pss (ka+kb))
      (offsetRight t pss (ka+kb)) ka (kb-(dropped pss).length) := by
  have va : Valid (kept s pss) := hs.without _
  have vb := ht.rest pss
  have act (p) (hp : p ∈ E) : p.1 ∈ s.pos ∧ p.2 ∈ (rest t pss).pos :=
    ⟨(h.active _ hp).1,(rest_mem ht).mpr ⟨(h.active _ hp).2,miss p hp⟩⟩
  have card : E.card ≤ (rest t pss).pos.length := by
    rw [← List.toFinset_card_of_nodup vb.nd,← card_image_of_injOn h.order.second]
    exact card_le_card (active_sub (fun p hp => (act p hp).2))
  have len := rest_length ht hc
  have z := h.right
  have g : Realizes (kept s pss) (rest t pss) E ka (kb-(dropped pss).length) := by
    refine ⟨act,h.order,h.left,by omega,?_,fun _ hp _ hq =>
      (restore_rule hc sp h.order act ht all hp hq).mp (h.arcs _ hp _ hq)⟩
    intro p hp
    rw [rest,letter_after]
    exact h.letters _ hp
  have x (i) (e : tag (pins pss) i ≠ none) : i ∈ E.image Prod.fst := by
    cases v : tag (pins pss) i with
    | none => contradiction
    | some j => exact mem_image.mpr ⟨_,all _ (tag_some v),rfl⟩
  have y (i) (e : tag (diagonal (pins pss)) i ≠ none) : i ∈ E.image Prod.snd := by
    cases v : tag (diagonal (pins pss)) i with
    | none => contradiction
    | some j =>
      obtain ⟨p,hp,a⟩ := (tag_diag.mp v).2
      exact mem_image.mpr ⟨_,all _ hp,a⟩
  exact ⟨by omega,(g.stretch va vb (tag_agree h.order all) x y (ka+kb)).feasible
    (va.expand _ _) (vb.expand _ _)⟩

end CrossingDeletion
