module

public import SparseBirooted.Prune

@[expose] public section

namespace SparseBirooted

variable {α : Type} [DecidableEq α]

theorem keep_iff (Q : List (Quartet α)) (x y : α) (q : Quartet α) :
    keep Q x y q = true ↔ ∀ v, q.Uses v → retain Q x y v = true := by
  simp only [keep, List.all_eq_true, Quartet.Uses, List.mem_cons, List.not_mem_nil, or_false]

/-- `thm:core` Each omitted quartet has an ordinary label used nowhere else. -/
theorem dropped_private (Q : List (Quartet α)) (x y : α)
    (q : Quartet α) (hq : q ∈ Q) (h : keep Q x y q ≠ true) :
    ∃ v, q.Uses v ∧ v ≠ x ∧ v ≠ y ∧ occurrences v Q = 1 ∧
      ∀ r ∈ Q, r.Uses v → r = q := by
  rw [ne_eq,keep_iff] at h
  obtain ⟨v,hv⟩ := not_forall.mp h
  obtain ⟨hu,hr⟩ := not_imp.mp hv
  simp only [retain,decide_eq_true_eq,not_or,not_le] at hr
  let marked := Q.filter (fun r => decide (r.Uses v))
  have hq' : q ∈ marked := List.mem_filter.mpr ⟨hq,decide_eq_true hu⟩
  have hl : occurrences v Q = marked.length := List.countP_eq_length_filter
  have hp := List.length_pos_of_mem hq'
  have one : marked.length = 1 := by omega
  refine ⟨v,hu,hr.1,hr.2.1,hl.trans one,?_⟩
  intro r hmem huse
  have hr' : r ∈ marked := List.mem_filter.mpr ⟨hmem,decide_eq_true huse⟩
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp one
  simp [ht] at hq' hr'
  exact hr'.trans hq'.symm

/-- `thm:core` Deleting all such quartets at once preserves consistency. -/
theorem core_records (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) : Consistent L Q ↔ Consistent L (core Q x y) := by
  constructor
  · rintro ⟨T,hT,hL,hd⟩
    exact ⟨T,hT,hL,fun q hq => hd q (List.mem_filter.mp hq).1⟩
  intro h
  have restore (R : List (Quartet α)) (hr : R ⊆ Q) :
      Consistent L (R ++ core Q x y) := by
    induction R with
    | nil => exact h
    | cons q rs ih =>
      have hq : q ∈ Q := hr List.mem_cons_self
      have hs : rs ⊆ Q := fun _ ht => hr (List.mem_cons_of_mem _ ht)
      have hh := ih hs
      by_cases hm : q ∈ rs ++ core Q x y
      · obtain ⟨T,hT,hL,hd⟩ := hh
        refine ⟨T,hT,hL,fun t ht => hd t ?_⟩
        rcases List.mem_cons.mp ht with rfl|ht <;> assumption
      have hn : keep Q x y q ≠ true :=
        fun hk => hm (List.mem_append_right _ (List.mem_filter.mpr ⟨hq,hk⟩))
      obtain ⟨v,hv,_,_,_,hu⟩ := dropped_private Q x y q hq hn
      apply (private_quartet L (rs ++ core Q x y) q (g.valid q hq) (g.listed q hq) v hv ?_).mpr hh
      intro t ht ht'
      have hmem : t ∈ Q := by
        rcases List.mem_append.mp ht with hs'|hs'
        · exact hs hs'
        · exact (List.mem_filter.mp hs').1
      exact hm (hu _ hmem ht' ▸ ht)
  obtain ⟨T,hT,hL,hd⟩ := restore Q (fun _ ht => ht)
  exact ⟨T,hT,hL,fun q hq => hd _ (List.mem_append_left _ hq)⟩

/-- `lem:surgery` Filtering out unused labels preserves consistency if a label survives. -/
theorem ignore_unused (L : List α) (Q : List (Quartet α)) (p : α → Bool) (x : α)
    (hx : x ∈ L) (hpx : p x = true)
    (hQ : ∀ q ∈ Q, ∀ v, q.Uses v → p v = true) :
    Consistent L Q ↔ Consistent (L.filter p) Q := by
  let R := L.filter (fun v => !p v)
  have base : Consistent L Q ↔ Consistent (R ++ L.filter p) Q := by
    have e (v : α) : v ∈ R ++ L.filter p ↔ v ∈ L := by
      cases hp : p v <;> simp [R, hp]
    simp only [Consistent, e]
  rw [base]
  have remove (S : List α) (hs : ∀ v ∈ S, p v = false) :
      Consistent (S ++ L.filter p) Q ↔ Consistent (L.filter p) Q := by
    induction S with
    | nil => rfl
    | cons v vs ih =>
      have hh := ih fun w hw => hs w (List.mem_cons_of_mem _ hw)
      rw [← hh, List.cons_append]
      by_cases hm : v ∈ vs ++ L.filter p
      · have e (a : α) : a ∈ v :: (vs ++ L.filter p) ↔ a ∈ vs ++ L.filter p := by
          rw [List.mem_cons]
          exact or_iff_right_of_imp (by rintro rfl; exact hm)
        simp only [Consistent, e]
      apply unused_taxon _ _ _ x (List.mem_append_right _ (List.mem_filter.mpr ⟨hx,hpx⟩)) hm
      intro q hq hu
      have h := hQ q hq v hu
      rw [hs v List.mem_cons_self] at h
      contradiction
  apply remove
  intro v hv
  simpa using (List.mem_filter.mp hv).2

/-- `thm:core` Retained quartets use only retained taxa. -/
theorem core_listed (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    ∀ q ∈ core Q x y, ∀ v, q.Uses v → v ∈ coreTaxa L Q x y := by
  intro q hq v hv
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hq
  exact List.mem_filter.mpr ⟨g.listed q hm v hv, (keep_iff ..).mp hk v hv⟩

/-- `thm:core` The reduced instance is equivalent to the input. -/
theorem kernel_iff (L : List α) (Q : List (Quartet α)) (x y : α)
    (g : Active L Q x y) :
    Consistent L Q ↔ Consistent (coreTaxa L Q x y) (core Q x y) := by
  rw [core_records L Q x y g]
  exact ignore_unused L _ _ x g.first (by simp [retain]) (fun q hq => (keep_iff ..).mp
    (List.mem_filter.mp hq).2)

end SparseBirooted
