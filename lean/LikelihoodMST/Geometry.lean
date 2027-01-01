module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

section

variable {I E : Type}

private def leaves : Tree I E → List I
  | .here i => [i]
  | .join t u => leaves t ++ leaves u
  | .step _ t => leaves t

private theorem leaves_observations (t : Tree I E) :
    (leaves t : Multiset I) = observations t := by
  induction t with
  | here i => rfl
  | join t u ht hu => rw [leaves, ← Multiset.coe_add, ht, hu, observations]
  | step e t ht => exact ht

variable [DecidableEq I]

private theorem active_leaf (s : Finset I) (t : Tree I E) (ha : active s t) :
    ∃ i ∈ s, i ∈ leaves t := by
  induction t with
  | here i => exact ⟨i, by simpa [active] using ha, by simp [leaves]⟩
  | step _ t ht => exact ht ha
  | join t u ht hu =>
    rw [active, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · obtain ⟨i, hi, ht'⟩ := ht ha
      exact ⟨i, hi, List.mem_append_left _ ht'⟩
    · obtain ⟨i, hi, hu'⟩ := hu ha
      exact ⟨i, hi, List.mem_append_right _ hu'⟩

variable [DecidableEq E]

private theorem absent {e : E} {t : Tree I E} (s : Finset I) (he : e ∉ branches t) :
    e ∉ paths s t ∧ e ∉ spanEdges s t := by
  induction t with
  | here i => simp [paths, spanEdges]
  | step d t ht =>
    simp only [branches, Multiset.mem_add, Multiset.mem_singleton, not_or] at he
    rw [paths, spanEdges]
    split <;> simp [he.1, (ht he.2).1, (ht he.2).2]
  | join t u ht hu =>
    simp only [branches, Multiset.mem_add, not_or] at he
    rw [paths, spanEdges]
    split <;> simp [(ht he.1).1, (ht he.1).2, (hu he.2).1, (hu he.2).2]

/-- A root path using the edge ends in the block below it. A span using the edge
has retained leaves both inside and outside the block. -/
private def EdgeBlock (e : E) (b : List I) (t : Tree I E) : Prop :=
  ∀ s, (e ∈ paths s t → ∃ i ∈ s, i ∈ b) ∧
    (e ∈ spanEdges s t → (∃ i ∈ s, i ∈ b) ∧ ∃ i ∈ s, i ∉ b)

private theorem join_block {e : E} {b : List I} {t u : Tree I E}
    (hb : b <:+: leaves t) (ht : EdgeBlock e b t) (hu : e ∉ branches u)
    (hd : (leaves t).Disjoint (leaves u)) : EdgeBlock e b (.join t u) := by
  intro s
  obtain ⟨hp, hs⟩ := ht s
  obtain ⟨hp', hs'⟩ := absent s hu
  have hpath : e ∈ paths s t ∪ paths s u → ∃ i ∈ s, i ∈ b :=
    fun h ↦ hp ((Finset.mem_union.mp h).resolve_right hp')
  refine ⟨hpath, ?_⟩
  rw [spanEdges]
  split
  · rename_i ha
    obtain ⟨i, hi, hiu⟩ := active_leaf s u (Bool.and_eq_true_iff.mp ha).2
    exact fun h ↦ ⟨hpath h, i, hi, fun hib ↦ hd (hb.subset hib) hiu⟩
  · exact fun h ↦ hs ((Finset.mem_union.mp h).resolve_right hs')

private theorem edge_block (e : E) (t : Tree I E)
    (hl : (leaves t).Nodup) (he : (branches t).Nodup) :
    ∃ b : List I, b <:+: leaves t ∧ EdgeBlock e b t := by
  induction t with
  | here i => exact ⟨[i], List.infix_rfl, by simp [EdgeBlock, paths, spanEdges]⟩
  | step d t ht =>
    obtain ⟨-, hnd, hd⟩ := Multiset.nodup_add.mp he
    by_cases h : e = d
    · subst d
      refine ⟨leaves t, List.infix_rfl, fun s ↦ ?_⟩
      have hn : e ∉ branches t := Multiset.disjoint_left.mp hd (by simp)
      refine ⟨?_, fun hs ↦ ((absent s hn).2 hs).elim⟩
      rw [paths]
      split
      · rename_i ha
        exact fun _ ↦ active_leaf s t ha
      · simp
    · obtain ⟨b, hb, hb'⟩ := ht hl hnd
      refine ⟨b, hb, fun s ↦ ⟨?_, (hb' s).2⟩⟩
      rw [paths]
      split
      · simpa only [Finset.mem_insert, h, false_or] using (hb' s).1
      · simp
  | join t u ht hu =>
    obtain ⟨hlt, hlu, hdis⟩ := List.nodup_append'.mp hl
    obtain ⟨het, heu, hd⟩ := Multiset.nodup_add.mp he
    by_cases h : e ∈ branches t
    · obtain ⟨b, hb, hb'⟩ := ht hlt het
      exact ⟨b, hb.trans List.infix_append_left,
        join_block hb hb' (Multiset.disjoint_left.mp hd h) hdis⟩
    · obtain ⟨b, hb, hb'⟩ := hu hlu heu
      refine ⟨b, hb.trans List.infix_append_right, ?_⟩
      simpa only [EdgeBlock, paths, spanEdges, Bool.and_comm, Finset.union_comm] using
        join_block hb hb' h hdis.symm

private theorem crosses {x y : I} {t : Tree I E} {e : E} {b : List I}
    (hb : EdgeBlock e b t) (h : e ∈ spanEdges {x, y} t) : ¬ (x ∈ b ↔ y ∈ b) := by
  obtain ⟨hin, hout⟩ := (hb {x, y}).2 h
  intro heq
  simp [heq] at hin hout
  exact hout hin

private theorem block_indices {a b c l : List I} (hl : l.Nodup)
    (heq : a ++ b ++ c = l) (x : I) :
    x ∈ b ↔ a.length ≤ l.idxOf x ∧ l.idxOf x < a.length + b.length := by
  subst l
  have ha := ((List.prefix_append a b).trans (List.prefix_append _ c)).mem_iff_idxOf_lt_length x
  have hab := (List.prefix_append (a ++ b) c).mem_iff_idxOf_lt_length x
  rw [List.mem_append, List.length_append] at hab
  rw [← not_lt, ← ha, ← hab]
  exact ⟨fun hx ↦ ⟨fun h ↦ hl.of_append_left.disjoint h hx, Or.inr hx⟩,
    fun h ↦ h.2.resolve_left h.1⟩

/-- A crossing can start only just before the block or at its last index. -/
private theorem crossing_bound {m lo hi : ℕ} {D : Finset (Fin m)} (hhi : hi ≤ m)
    (hcross : ∀ z ∈ D, ¬ ((lo ≤ z.val ∧ z.val < hi) ↔
      (lo ≤ (finRotate m z).val ∧ (finRotate m z).val < hi))) : D.card ≤ 2 := by
  refine le_trans (Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn)
    (Finset.card_le_two (a := if lo = 0 then m - 1 else lo - 1) (b := hi - 1))
  intro z hz
  have hc := hcross z hz
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  cases m with
  | zero => exact z.elim0
  | succ m =>
    rw [coe_finRotate] at hc
    split at hc
    · subst z
      rw [Fin.val_last] at hc ⊢
      split <;> omega
    · split <;> omega

end

/-- Construction of the order with path load at most two. Paper `lem:tour`. -/
theorem tour_exists {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (t : Tree I E) (ho : observations t = (Finset.univ : Finset I).val)
    (he : (branches t).Nodup) :
    ∃ order : Fin (Fintype.card I) ≃ I, ∀ e : E, (Finset.univ.filter fun z =>
      e ∈ spanEdges {(around order z).1, (around order z).2} t).card ≤ 2 := by
  have hl := (leaves_observations t).trans ho
  have hnd : (leaves t).Nodup := by
    rw [← Multiset.coe_nodup, hl]
    exact Finset.univ.nodup
  have hall (x : I) : x ∈ leaves t := by
    rw [← Multiset.mem_coe, hl]
    exact Finset.mem_univ x
  have hlen : (leaves t).length = Fintype.card I := by
    rw [← Multiset.coe_card, hl]
    exact Finset.card_univ
  let order := (finCongr hlen.symm).trans (hnd.getEquivOfForallMemList _ hall)
  have hidx (z : Fin (Fintype.card I)) : (leaves t).idxOf (order z) = z.val :=
    hnd.idxOf_getElem z.val (hlen.symm ▸ z.isLt)
  refine ⟨order, fun e ↦ ?_⟩
  obtain ⟨b, ⟨a, c, heq⟩, hb⟩ := edge_block e t hnd he
  have hhi : a.length + b.length ≤ Fintype.card I := by
    rw [← hlen, ← heq, List.length_append, List.length_append]
    exact Nat.le_add_right _ _
  have hmem (z : Fin (Fintype.card I)) :
      order z ∈ b ↔ a.length ≤ z.val ∧ z.val < a.length + b.length := by
    rw [block_indices hnd heq, hidx]
  refine crossing_bound (lo := a.length) hhi ?_
  intro z hz
  rw [← hmem, ← hmem]
  exact crosses hb (Finset.mem_filter.mp hz).2

end LikelihoodMST
