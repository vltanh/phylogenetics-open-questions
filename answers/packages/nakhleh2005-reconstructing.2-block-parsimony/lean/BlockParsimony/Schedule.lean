module

public import BlockParsimony.Structure
public import BlockParsimony.Height

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A B : Type} {g : Net V} {vs : List V} {P : Partition V B}
variable {k : ℕ} {b : B} {v u : V}

theorem part_mem : v ∈ (partOf g vs P b).nodes ↔ v ∈ vs ∧ P.tag v = b := by
  simp [partOf]

theorem Split.piece (H : Split P g vs k) (b : B) :
    (partOf g vs P b).closed g ∧ ((partOf g vs P b).bits g).card ≤ k := by
  have he : (partOf g vs P b).nodes.toFinset = body P vs b := by
    ext u
    simp [mem_body,part_mem]
  constructor
  · intro u hu i
    obtain ⟨hu,ht⟩ := part_mem.mp hu
    by_cases hn : u = P.entry b
    · subst u
      exact Or.inr (parent_eq (H.single b) i)
    · have hi := H.inside u hu (by rwa [ht]) i
      rw [ht] at hi
      exact Or.inl (part_mem.mpr (mem_body.mp hi))
  · rw [Piece.bits,he]
    exact H.width b

theorem Net.Ordered.join {tail : List V}
    (h : g.Ordered vs) (ht : g.Ordered tail) (q : V → Bool)
    (hs : ∀ v ∈ vs, q v = true → v ∉ tail)
    (hc : ∀ v ∈ vs, q v = true → ∀ i,
      q (g.parent v i) = true ∨ g.parent v i ∈ tail ∨ g.parent v i = g.sink) :
    g.Ordered (vs.filter q ++ tail) := by
  induction vs with
  | nil => exact ht
  | cons u l ih =>
    rw [Net.Ordered] at h
    have hl := ih h.2.2.2 (fun v hv => hs _ (List.mem_cons_of_mem _ hv))
      (fun v hv => hc _ (List.mem_cons_of_mem _ hv))
    rw [List.filter_cons]
    split
    · rename_i he
      rw [List.cons_append,Net.Ordered]
      refine ⟨h.1,?_,?_,hl⟩
      · intro hu
        rcases List.mem_append.mp hu with h'|h'
        · exact h.2.1 (List.mem_filter.mp h').1
        · exact hs u (by simp) he h'
      · intro i
        rcases hc u (by simp) he i with hi|hi|hi
        · exact (h.2.2.1 i).imp_left fun hv =>
            List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hv,hi⟩))
        · exact Or.inl (List.mem_append.mpr (Or.inr hi))
        · exact Or.inr hi
    · exact hl

theorem partial_schedule (H : Split P g vs k) (q : Survey P g vs)
    (S : Finset B) (closed : ∀ b ∈ S, P.before g b = g.sink ∨ P.tag (P.before g b) ∈ S) :
    ∃ l : List (Piece V), g.Ordered (layout l) ∧
      (∀ u, u ∈ layout l ↔ u ∈ vs ∧ P.tag u ∈ S) ∧
      ∀ p ∈ l, p.closed g ∧ (p.bits g).card ≤ k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨b,hb,maximum⟩ := exists_max_image S (fun c => q.depth (P.entry c)) hs
      have low (c) (hc : c ∈ S) (he : P.before g c ≠ g.sink) :
          P.tag (P.before g c) ≠ b := by
        intro h
        have hu := pinned_parent H.ordered (H.port c).1 (i:=false) he
        have hg := q.high (P.before g c) hu
        rw [h] at hg
        have hl := maximum c hc
        have hm := q.top c
        rw [ite_eq_right he] at hm
        omega
      have fresh (c) (hc : c ∈ S) :
          P.before g c = g.sink ∨ P.tag (P.before g c) ∈ S.erase b := by
        by_cases he : P.before g c = g.sink
        · exact Or.inl he
        exact Or.inr (mem_erase.mpr ⟨low c hc he,(closed _ hc).resolve_left he⟩)
      obtain ⟨l,hl,hw,hn⟩ := ih (S.erase b) (erase_ssubset hb)
        (fun c hc => fresh c (mem_erase.mp hc).2)
      refine ⟨partOf g vs P b :: l,?_,?_,?_⟩
      · change g.Ordered ((partOf g vs P b).nodes ++ layout l)
        refine H.ordered.join hl (fun u => decide (P.tag u = b)) ?_ ?_
        · intro u _ hu hm
          exact (mem_erase.mp ((hw u).mp hm).2).1 (of_decide_eq_true hu)
        · intro u hu h' i
          have hm : u ∈ (partOf g vs P b).nodes := part_mem.mpr ⟨hu,of_decide_eq_true h'⟩
          rcases (H.piece b).1 u hm i with hi|hi
          · exact Or.inl (decide_eq_true (part_mem.mp hi).2)
          · change g.parent u i = P.before g b at hi
            rcases fresh b hb with he|he
            · exact Or.inr (Or.inr (hi.trans he))
            · by_cases hz : g.parent u i = g.sink
              · exact Or.inr (Or.inr hz)
              exact Or.inr (Or.inl ((hw _).mpr ⟨pinned_parent H.ordered hu hz,by rwa [hi]⟩))
      · intro u
        change u ∈ (partOf g vs P b).nodes ++ layout l ↔ _
        rw [List.mem_append,part_mem,hw,mem_erase]
        by_cases he : P.tag u = b <;> simp [he,hb]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact H.piece b
        · exact hn _ hp
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨[],by simp [layout,Net.Ordered]⟩

theorem Split.schedule [Fintype B] (H : Split P g vs k) :
    ∃ l, Scheduled g vs k l := by
  obtain ⟨q⟩ := H.survey
  obtain ⟨l,ho,he,hp⟩ := partial_schedule H q univ (fun _ _ => Or.inr (mem_univ _))
  exact ⟨l,ho,fun _ h => (hp _ h).1,by ext v;simp [he],fun _ h => (hp _ h).2⟩

theorem Split.scheduled [Fintype B] [Nonempty A] {I : Type} [Fintype I]
    (H : Split P g vs k) (w : I → ℕ) (order : List I)
    (ho : order.Nodup) (ht : ∀ i, i ∈ order) (q : Table V (I → A)) :
    ∃ l, Scheduled g vs k l ∧ words g l w order q = optimum g (distance w) vs q := by
  obtain ⟨l,hl⟩ := H.schedule
  refine ⟨l,hl,?_⟩
  rw [words_exact hl.1 hl.2.1 w order ho ht]
  simp only [optimum,bill,hl.2.2.1]

end
end BlockParsimony
