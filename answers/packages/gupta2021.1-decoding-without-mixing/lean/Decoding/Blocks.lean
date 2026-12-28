module
public import Decoding.Columns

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

private lemma locate (z : Fin b → Bool) (indices : List (Fin b))
    (pre post : Alignment (Fin 2 × Fin b)) (c : Finset (Fin 2 × Fin b))
    (eq : indices.flatMap (packet z) = pre ++ c :: post) :
    ∃ i left right head tail, indices = left ++ i :: right ∧
      pre = left.flatMap (packet z) ++ head ∧ packet z i = head ++ c :: tail := by
  induction indices generalizing pre with
  | nil => simp at eq
  | cons i is ih =>
    rw [List.flatMap_cons] at eq
    rcases List.append_eq_append_iff.mp eq with ⟨xs,rfl,h⟩ | ⟨_ | ⟨d,ds⟩,h,h'⟩
    · obtain ⟨j,l,r,a,t,rfl,rfl,e⟩ := ih xs h
      exact ⟨j,i::l,r,a,t,by simp,by simp,e⟩
    · simp only [List.append_nil] at h
      simp only [List.nil_append] at h'
      obtain ⟨j,l,r,a,t,rfl,ha,e⟩ := ih [] (by simpa using h'.symm)
      exact ⟨j,i::l,r,a,t,by simp,by simp [h,← ha],e⟩
    · rw [List.cons_append, List.cons.injEq] at h'
      exact ⟨i,[],is,pre,ds,rfl,by simp,by rw [h,← h'.1]⟩

/-- Block boundaries have the same prefix in each sampled path. -/
lemma recombine (bits : List (Fin b → Bool)) (z : Fin b → Bool)
    (hit : ∀ i, ∃ u ∈ bits, u i = z i) :
    SupportedPath (blockRows b) (bits.map asAlignment) (asAlignment z) := by
  refine ⟨valid _, ?_⟩
  intro pre post c eq
  rw [expand] at eq
  obtain ⟨i,l,r,a,t,hidx,hpre,hpacket⟩ := locate z _ _ _ _ eq
  obtain ⟨u, hu, hi⟩ := hit i
  refine ⟨asAlignment u, List.mem_map.mpr ⟨u,hu,rfl⟩,
    l.flatMap (packet u) ++ a, t ++ r.flatMap (packet u), ?_, ?_⟩
  · have e : packet u i = packet z i := by simp [packet,hi]
    rw [expand, hidx, List.flatMap_append, List.flatMap_cons, e, hpacket]
    simp
  · rw [hpre]
    have e := (boundary z l).symm.trans (boundary u l)
    funext j
    simp only [«prefix», List.map_append, List.sum_append]
    exact congrArg (· + _) (congrFun e j)

lemma path (bits : List (Fin b → Bool)) (hit : ∀ i, ∃ z ∈ bits, z i = true) :
    SupportedPath (blockRows b) (bits.map asAlignment) (asAlignment (fun _ => true)) :=
  recombine bits _ hit

lemma column_bit (z : Fin b → Bool) (x : Fin 2 × Fin b) :
    columnAt (asAlignment z) x =
      if z x.2 then {(0,x.2), (1,x.2)} else {x} := by
  apply atOfMem (valid z)
  · rw [expand, List.mem_flatMap]
    refine ⟨x.2,List.mem_finRange _,?_⟩
    obtain ⟨r,i⟩ := x
    fin_cases r <;> cases h : z i <;> simp [packet,h]
  · obtain ⟨r,i⟩ := x
    fin_cases r <;> cases z i <;> simp

end Decoding.Blocks
