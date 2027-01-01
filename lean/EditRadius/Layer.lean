module

public import EditRadius.Scripts

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem event_mem_steps {L i : ℕ} {A : Finset ℕ} {a : Event}
    (h : eventOK L A i a) : a ∈ steps L A := by
  refine mem_image.mpr ⟨(a.pos,a.read,a.emit),
    mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_univ _,?_⟩⟩,rfl⟩
  · have bound := h.2.1
    unfold advance at bound
    dsimp
    omega
  · change a.emit ∈ insert none (A.image some)
    cases he : a.emit with
    | none => exact mem_insert_self ..
    | some c => exact mem_insert_of_mem (mem_image.mpr ⟨c,h.2.2.2 _ (by simp [he]),rfl⟩)

theorem label_tag {P : Grid} {j : ℕ} {a : Event} {z : Key}
    (h : z ∈ labelKeys P j a) : z.1 = j := by
  rw [labelKeys,mem_insert,mem_insert,mem_image] at h
  rcases h with rfl|rfl|⟨_,_,rfl⟩ <;> rfl

theorem trace_tag {P : Grid} {j : ℕ} {s : List Event} {z : Key}
    (h : z ∈ traceKeys P j s) : j ≤ z.1 := by
  induction s generalizing j with
  | nil => simp [traceKeys] at h
  | cons a s ih =>
    rcases mem_union.mp h with first|tail
    · exact (label_tag first).ge
    exact Nat.le_of_succ_le (ih tail)

theorem split_keys (P : Grid) (K : Finset Key) (j : ℕ) (a : Event) (s : List Event) :
    (∀ z ∈ K, j ≤ z.1 → z ∈ traceKeys P j (a::s)) ↔
      (∀ z ∈ K, z.1 = j → z ∈ labelKeys P j a) ∧
      (∀ z ∈ K, j+1 ≤ z.1 → z ∈ traceKeys P (j+1) s) := by
  simp only [traceKeys,mem_union]
  constructor
  · intro h
    constructor
    · intro z hz eq
      exact (h z hz eq.ge).resolve_right fun t => by have := trace_tag t; omega
    intro z hz ge
    exact (h z hz (Nat.le_of_succ_le ge)).resolve_left fun t => by have := label_tag t; omega
  rintro ⟨first,tail⟩ z hz ge
  rcases Nat.eq_or_lt_of_le ge with eq|lt
  · exact Or.inl (first z hz eq.symm)
  exact Or.inr (tail z hz lt)

private theorem layer_suffix (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (K : Finset Key) (j : ℕ) (prev : Option Event) (xs : List (Shape r)) :
    layer P r W A K j prev xs ↔
      ∃ s, legal W.length A (prev.elim 0 advance) s ∧ profile P r W prev s = xs ∧
        ∀ z ∈ K, j ≤ z.1 → z ∈ traceKeys P j s := by
  induction xs generalizing j prev with
  | nil =>
    rw [layer]
    constructor
    · intro h
      exact ⟨[],trivial,rfl,fun z hz ge => False.elim (Nat.not_lt.mpr ge (h z hz))⟩
    rintro ⟨s,_,eq,keys⟩
    cases s with
    | nil => simpa [traceKeys] using keys
    | cons => simp [profile] at eq
  | cons x xs ih =>
    rw [layer]
    constructor
    · rintro ⟨a,_,ok,eq,first,tail⟩
      obtain ⟨s,hs,es,keys⟩ := (ih _ _).mp tail
      exact ⟨a::s,⟨ok,hs⟩,by rw [profile,eq,es],(split_keys ..).mpr ⟨first,keys⟩⟩
    rintro ⟨s,hs,eq,keys⟩
    cases s with
    | nil => simp [profile] at eq
    | cons a s =>
      rw [legal] at hs
      rw [profile,List.cons.injEq] at eq
      obtain ⟨first,tail⟩ := (split_keys ..).mp keys
      exact ⟨a,event_mem_steps hs.1,hs.1,eq.1,first,(ih _ _).mpr ⟨s,hs.2,eq.2,tail⟩⟩

/-- **Lemma 4** (`lem:profile`). Layer feasibility is equivalent to realization of a prescribed profile and keys. -/
theorem layer_spec (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (K : Finset Key) (xs : List (Shape r)) :
    layer P r W A K 0 none xs ↔
      ∃ s, legal W.length A 0 s ∧ profile P r W none s = xs ∧
        K ⊆ traceKeys P 0 s := by
  simpa only [Option.elim_none,Nat.zero_le,true_implies,subset_iff] using
    layer_suffix P r W A K 0 none xs

private theorem profile_bits (P : Grid) (r : ℕ) (W : Word) (prev : Option Event)
    (s : List Event) :
    (profile P r W prev s).countP Prod.fst = s.countP Event.read ∧
    (profile P r W prev s).countP (fun x => x.2.1) = s.countP (fun a => a.emit.isSome) := by
  induction s generalizing prev with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih =>
    obtain ⟨read,emit⟩ := ih (some a)
    simp only [profile,List.countP_cons,read,emit]
    exact ⟨rfl,rfl⟩

/-- **Lemma 4** (`lem:profile`). All realizations of a profile have the same output length. -/
theorem equal_output_length (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ)
    (s t : List Event) (hs : legal W.length A 0 s) (ht : legal W.length A 0 t)
    (hp : profile P r W none s = profile P r W none t) :
    (write 0 W s).length = (write 0 W t).length := by
  have length (u : List Event) (h : legal W.length A 0 u) :
      (write 0 W u).length + (profile P r W none u).countP Prod.fst =
        W.length + (profile P r W none u).countP (fun x => x.2.1) := by
    obtain ⟨read,emit⟩ := profile_bits P r W none u
    rw [read,emit,List.countP_eq_length_filter,List.countP_eq_length_filter]
    exact census_length W 0 A u (by simpa using h)
  have source := length s hs
  rw [hp] at source
  exact Nat.add_right_cancel (source.trans (length t ht).symm)

end EditRadius
