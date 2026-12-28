module
public import CrossingDeletion.Collapse
@[expose] public noncomputable section
namespace CrossingDeletion
open scoped Classical
open Finset
variable {s t : Word} {ka kb K i j u v : ℕ} {ps : List Pair} {p q : Pair}

variable {E : Finset Pair} {a b : List ℕ} {D U : Finset ℕ}

variable {es M N : List Pair} {pss : List (Pair × Choice)} {F : Finset Pair}


def edgeAt (t : Word) (e : Pair) := e.1 ∈ t.pos ∧ e.2 ∈ t.pos ∧ t.arc e.1 e.2

def atEnd (e : Pair) (x : ℕ) := x = e.1 ∨ x = e.2

theorem Valid.eq_edge (h : Valid t) (a : edgeAt t p) (b : edgeAt t q)
    (hi : atEnd p i) (hj : atEnd q i) : p = q := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨r,s,f⟩ := b
  have x := h.2.1 w u v
  have y := h.2.1 f r s
  rcases hi with e|e <;> rcases hj with g|g
  · have eq : p.1 = q.1 := by omega
    rw [eq] at w
    exact Prod.ext eq (h.2.2 _ r _ v _ s (.inl w) (.inl f))
  · have eq : p.1 = q.2 := by omega
    rw [eq] at w
    have := h.2.2 _ s _ v _ r (.inl w) (.inr f)
    omega
  · have eq : p.2 = q.1 := by omega
    rw [eq] at w
    have := h.2.2 _ r _ u _ s (.inr w) (.inl f)
    omega
  have eq : p.2 = q.2 := by omega
  rw [eq] at w
  exact Prod.ext (h.2.2 _ s _ u _ r (.inr w) (.inr f)) eq

def omitAt (z : Pair × Choice) := match z.2 with
  | .dropLeft => some z.1.1
  | .dropRight => some z.1.2
  | .keep _ _ => none

theorem omit_end {z} (h : omitAt z = some i) : atEnd z.1 i := by
  obtain ⟨e,c⟩ := z
  cases c <;> simp [omitAt,atEnd] at * <;> tauto

def anchor (e : Pair) (u v : ℕ) (p : Pair) :=
  p = (u,e.1) ∨ p = (v,e.2)

theorem pins_iff : p ∈ pins pss ↔
    ∃ e i j, (e,Choice.keep i j) ∈ pss ∧ anchor e i j p := by
  rw [pins,List.mem_flatMap]
  constructor
  · rintro ⟨⟨e,c⟩,a,b⟩
    cases c with
    | dropLeft | dropRight => simp at b
    | keep i j => exact ⟨_,_,_,a,by simpa [anchor] using b⟩
  rintro ⟨e,i,j,h,a⟩
  exact ⟨_,h,by simpa [anchor] using a⟩

theorem kept_iff : p ∈ keptArcs pss ↔
    ∃ e, (e,Choice.keep p.1 p.2) ∈ pss := by
  rw [keptArcs,List.mem_filterMap]
  constructor
  · rintro ⟨⟨e,c⟩,a,b⟩
    cases c with
    | dropLeft | dropRight => simp at b
    | keep i j =>
      change some (i,j) = some p at b
      rw [← Option.some.inj b]
      exact ⟨_,a⟩
  rintro ⟨e,h⟩
  exact ⟨_,h,rfl⟩

theorem dropped_iff : i ∈ dropped pss ↔ ∃ z ∈ pss, omitAt z = some i := by
  change i ∈ pss.filterMap omitAt ↔ _
  rw [List.mem_filterMap]

theorem keep_iff :
    Choice.keep i j ∈ Choices s t ka kb p ↔
      i ∈ s.pos ∧ j ∈ s.pos ∧ s.arc i j ∧ s.letter i = t.letter p.1 ∧
      s.letter j = t.letter p.2 ∧
      (s.pos.idxOf i ≤ t.pos.idxOf p.1 + ka ∧ t.pos.idxOf p.1 ≤ s.pos.idxOf i + kb) ∧
      (s.pos.idxOf j ≤ t.pos.idxOf p.2 + ka ∧ t.pos.idxOf p.2 ≤ s.pos.idxOf j + kb) := by
  simp [Choices,List.mem_flatMap,List.mem_filterMap]

theorem selected_unique {z w : Pair × Choice} (hc : Cover t (pss.map Prod.fst))
    (a : z ∈ pss) (b : w ∈ pss) (h : z.1 = w.1) : z = w := by
  exact List.inj_on_of_nodup_map hc.1 a b h

theorem selected_edge {z : Pair × Choice} (hc : Cover t (pss.map Prod.fst)) (a : z ∈ pss) :
    edgeAt t z.1 := hc.2.1 _ (List.mem_map_of_mem a)

theorem dedup_omit (h : pss.Nodup) (he : ∀ z ∈ pss, ∀ w ∈ pss, ∀ i,
    omitAt z = some i → omitAt w = some i → z = w) : (pss.filterMap omitAt).Nodup := by
  induction pss with
  | nil => simp
  | cons z l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp h
    have r := ih d (fun p hp q hq =>
      he p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
    rw [List.filterMap_cons]
    cases e : omitAt z with
    | none => exact r
    | some i =>
      refine List.nodup_cons.mpr ⟨?_,r⟩
      intro hn
      obtain ⟨w,hw,ew⟩ := List.mem_filterMap.mp hn
      exact n ((he _ (List.mem_cons_self ..) w (List.mem_cons_of_mem _ hw) i e ew).symm ▸ hw)

theorem deletions (ht : Valid t) (hc : Cover t (pss.map Prod.fst)) :
    (dropped pss).Nodup ∧ dropped pss ⊆ t.pos := by
  have eq {z w : Pair × Choice} (a : z ∈ pss) (b : w ∈ pss)
      (i) (hz : omitAt z = some i) (hw : omitAt w = some i) : z = w :=
    selected_unique hc a b (ht.eq_edge (selected_edge hc a) (selected_edge hc b)
      (omit_end hz) (omit_end hw))
  constructor
  · change (pss.filterMap omitAt).Nodup
    exact dedup_omit (hc.1.of_map Prod.fst) (fun _ a _ b => eq a b)
  intro i hi
  obtain ⟨z,hz,e⟩ := dropped_iff.mp hi
  obtain ⟨u,v,_⟩ := selected_edge hc hz
  rcases omit_end e with rfl|rfl
  · exact u
  exact v

end CrossingDeletion
