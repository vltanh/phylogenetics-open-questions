module
public import CrossingDeletion.Decisions
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


def kept (s : Word) (pss : List (Pair × Choice)) := removeArcs s (keptArcs pss)
def rest (t : Word) (pss : List (Pair × Choice)) :=
  (dropped pss).foldl drop (removeArcs t (pss.map Prod.fst))
def diagonal (M : List Pair) := M.map fun p => (p.2,p.2)

theorem Valid.rest (ht : Valid t) (pss) : Valid (CrossingDeletion.rest t pss) :=
  (ht.without _).after _

theorem rest_mem (ht : Valid t) :
    j ∈ (rest t pss).pos ↔ j ∈ t.pos ∧ j ∉ dropped pss :=
  after_mem (ht.without _)

theorem rest_arc :
    (rest t pss).arc i j ↔ t.arc i j ∧ (i,j) ∉ pss.map Prod.fst := by
  rw [rest,arc_after]
  rfl

theorem rest_length (ht : Valid t) (hc : Cover t (pss.map Prod.fst)) :
    (rest t pss).pos.length + (dropped pss).length = t.pos.length :=
  after_len (ht.without _) (deletions ht hc).1 (deletions ht hc).2

theorem tag_some (h : tag M i = some j) : (i,j) ∈ M := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  have v := List.find?_some hp
  have e : p.1 = i := beq_iff_eq.mp v
  rw [← e]
  exact List.mem_of_find?_eq_some hp

theorem tag_pinned (h : Chain M.toFinset) (hp : p ∈ M) : tag M p.1 = some p.2 := by
  cases e : tag M p.1 with
  | none =>
    have q : (tag M p.1).isSome = true := by
      simpa only [tag,Option.isSome_map,List.find?_isSome] using
        (show ∃ x ∈ M, (x.1 == p.1) = true from ⟨p,hp,by simp⟩)
    simp [e] at q
  | some j =>
    have eq := h.inj (List.mem_toFinset.mpr (tag_some e)) (List.mem_toFinset.mpr hp) (.inl rfl)
    exact congrArg some (congrArg Prod.snd eq)

theorem diag_chain (M : List Pair) : Chain (diagonal M).toFinset := by
  intro p hp q hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  rfl

theorem tag_diag : tag (diagonal M) i = some j ↔ i = j ∧ ∃ p ∈ M, p.2 = i := by
  constructor
  · intro h
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (tag_some h)
    exact ⟨(congrArg Prod.fst e).symm.trans (congrArg Prod.snd e),p,hp,congrArg Prod.fst e⟩
  rintro ⟨rfl,p,hp,rfl⟩
  exact tag_pinned (diag_chain M) (List.mem_map_of_mem hp)

theorem tag_inj (h : Chain M.toFinset) (i j z) (a : tag M i = some z) (b : tag M j = some z) :
    i = j := congrArg Prod.fst
      (h.inj (List.mem_toFinset.mpr (tag_some a)) (List.mem_toFinset.mpr (tag_some b)) (.inr rfl))

theorem tag_agree (h : Chain E) (a : ∀ p ∈ M, p ∈ E) :
    tagsAgree M (diagonal M) E := by
  intro p hp
  have hm : Chain M.toFinset := fun p x q y =>
    h p (a _ (List.mem_toFinset.mp x)) q (a _ (List.mem_toFinset.mp y))
  by_cases e : p ∈ M
  · exact (tag_pinned hm e).trans (tag_diag.mpr ⟨rfl,p,e,rfl⟩).symm
  cases hl : tag M p.1 with
  | some j =>
    have u := tag_some hl
    exact False.elim (e ((h.inj (a _ u) hp (.inl rfl)) ▸ u))
  | none =>
    cases hr : tag (diagonal M) p.2 with
    | none => rfl
    | some j =>
      obtain ⟨_,q,hq,z⟩ := tag_diag.mp hr
      exact False.elim (e ((h.inj (a _ hq) hp (.inr z)) ▸ hq))

end CrossingDeletion
