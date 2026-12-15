module
public import Decoding.Model

@[expose] public noncomputable section
namespace Decoding.Blocks

variable {b : ℕ}

private def packet (z : Fin b → Bool) (i : Fin b) : Alignment (Fin 2 × Fin b) :=
  if z i then [{(0,i), (1,i)}] else [{(0,i)}, {(1,i)}]

private lemma expand (z : Fin b → Bool) :
    asAlignment z = (List.finRange b).flatMap (packet z) := by
  rw [asAlignment, List.ofFn_eq_map, List.flatMap_def]
  rfl

private lemma occurrences (z : Fin b → Bool) (indices : List (Fin b))
    (x : Fin 2 × Fin b) :
    ((indices.flatMap (packet z)).filter fun c => decide (x ∈ c)).length =
      indices.count x.2 := by
  induction indices with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
      List.count_cons, add_comm]
    congr 1
    obtain ⟨u,j⟩ := x
    by_cases e : i = j
    · subst j
      fin_cases u <;> cases h : z i <;> simp [packet, h]
    · fin_cases u <;> cases h : z i <;> simp [packet, h, e, Ne.symm e]

private lemma same_index (z : Fin b → Bool) (i : Fin b)
    (c : Finset (Fin 2 × Fin b)) (hc : c ∈ packet z i)
    (x : Fin 2 × Fin b) (hx : x ∈ c) : x.2 = i := by
  cases h : z i
  · simp [packet, h] at hc
    rcases hc with rfl | rfl <;> simp at hx <;> rw [hx]
  · simp [packet, h] at hc
    subst c
    simp at hx
    rcases hx with rfl | rfl <;> rfl

private lemma ordered (z : Fin b → Bool) :
    (asAlignment z).Pairwise
      (fun c d => ∀ x ∈ c, ∀ y ∈ d, x.1 = y.1 → x.2.val < y.2.val) := by
  rw [expand, List.pairwise_flatMap]
  constructor
  · intro i _
    cases h : z i <;> simp [packet, h]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt c hc d hd x hx y hy _
    rw [same_index z _ c hc x hx, same_index z _ d hd y hy]
    simpa using lt

lemma valid (z : Fin b → Bool) : WellFormed (blockRows b) (asAlignment z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [expand, occurrences]
    exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)
  · intro c hc
    rw [expand, List.mem_flatMap] at hc
    obtain ⟨i, _, hi⟩ := hc
    constructor
    · cases e : z i
      · simp [packet, e] at hi
        rcases hi with rfl | rfl <;> simp
      · simp [packet, e] at hi
        subst c
        simp
    · intro x hx y hy hr
      exact Prod.ext hr ((same_index z i c hi x hx).trans (same_index z i c hi y hy).symm)
  · intro pre mid post c d eq
    have ho := ordered z
    rw [eq, List.pairwise_append, List.pairwise_cons] at ho
    exact ho.2.1.1 d (by simp)

private def paired (i : Fin b) : Finset (Fin 2 × Fin b) := {(0,i), (1,i)}

private lemma all_matches :
    asAlignment (fun _ : Fin b => true) = (List.finRange b).map paired := by
  rw [expand, List.map_eq_flatMap]
  rfl

private lemma boundary (z : Fin b → Bool) (indices : List (Fin b)) :
    «prefix» (blockRows b) (indices.map paired) =
      «prefix» (blockRows b) (indices.flatMap (packet z)) := by
  funext r
  unfold «prefix»
  induction indices with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.map_append, List.sum_append, ih]
    congr 1
    cases h : z i
    · simp [packet, paired, h, Finset.card_filter, -Finset.sum_boole]
    · simp [packet, paired, h]

lemma matched_mem (z : Fin b → Bool) (i : Fin b) (h : z i = true) :
    ({(0,i), (1,i)} : Finset (Fin 2 × Fin b)) ∈ asAlignment z := by
  rw [expand, List.mem_flatMap]
  exact ⟨i, List.mem_finRange i, by simp [packet, h]⟩

lemma path (bits : List (Fin b → Bool)) (hit : ∀ i, ∃ z ∈ bits, z i = true) :
    SupportedPath (blockRows b) (bits.map asAlignment) (asAlignment (fun _ => true)) := by
  refine ⟨valid _, ?_⟩
  intro pre post c eq
  rw [all_matches] at eq
  obtain ⟨xs, ys, e, rfl, rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨i, zs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨z, hz, hi⟩ := hit i
  refine ⟨asAlignment z, List.mem_map.mpr ⟨z, hz, rfl⟩, xs.flatMap (packet z),
    zs.flatMap (packet z), ?_, boundary z xs⟩
  rw [expand, e, List.flatMap_append, List.flatMap_cons]
  simp [packet, paired, hi]

end Decoding.Blocks
