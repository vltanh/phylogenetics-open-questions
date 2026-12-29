import CompleteCoverage.Defs

namespace CompleteCoverage

universe u v
variable {α : Type u} [DecidableEq α]

@[simp] theorem leaves_join (s t : Tree α) :
    leaves (join s t) = leaves s ∪ leaves t := by
  cases s <;> cases t <;> simp [join, leaves]

@[simp] theorem leaves_comb (xs : List α) : leaves (comb xs) = xs.toFinset := by
  induction xs with
  | nil => simp [comb, leaves]
  | cons a xs ih => simp [comb, ih, leaves]

theorem full_clade (t : Tree α) (h : t ≠ .empty) : Clade (leaves t) t := by
  cases t <;> simp_all [Clade, leaves]

theorem clade_subset {C : Finset α} {t : Tree α} (h : Clade C t) :
    C ⊆ leaves t := by
  induction t with
  | empty => exact False.elim h
  | leaf a =>
      change C = {a} at h
      simp [leaves, h]
  | fork s t ihs iht =>
      rcases h with h | h | h
      · exact h.subset
      · exact (ihs h).trans Finset.subset_union_left
      · exact (iht h).trans Finset.subset_union_right

theorem clade_join (C : Finset α) (hC : C.Nonempty) (s t : Tree α) :
    Clade C (join s t) ↔ C = leaves s ∪ leaves t ∨ Clade C s ∨ Clade C t := by
  cases s <;> cases t <;>
    simp [join, Clade, leaves, Finset.nonempty_iff_ne_empty.mp hC,
      or_assoc, or_comm, or_left_comm]

theorem valid_join {s t : Tree α} (hs : Valid s) (ht : Valid t)
    (hd : Disjoint (leaves s) (leaves t)) : Valid (join s t) := by
  cases s <;> cases t <;> simp_all [Valid, join]

theorem valid_comb (xs : List α) (h : xs.Nodup) : Valid (comb xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
      obtain ⟨ha, hx⟩ := List.nodup_cons.mp h
      apply valid_join (s := Tree.leaf a) (t := comb xs) (by trivial) (ih hx)
      simp [leaves, ha]

theorem valid_bicomb (c d : List α) (h : (c ++ d).Nodup) (b : α → Bool) :
    Valid (bicomb c d b) := by
  have h' : (d ++ c).Nodup := by
    exact List.nodup_append_comm.mp h
  apply valid_join (valid_comb _ (h.filter b))
    (valid_comb _ (h'.filter (fun x => !(b x))))
  rw [leaves_comb, leaves_comb, Finset.disjoint_left]
  intro x hx hy
  simp only [List.mem_toFinset, List.mem_filter] at hx hy
  simp [hx.2] at hy

@[simp] theorem leaves_bicomb (c d : List α) (b : α → Bool) :
    leaves (bicomb c d b) = (c ++ d).toFinset := by
  ext x
  simp only [bicomb, leaves_join, leaves_comb, Finset.mem_union,
    List.mem_toFinset, List.mem_filter, List.mem_append]
  cases b x <;> simp_all [or_comm]

@[simp] private theorem join_empty_right (t : Tree α) : join t .empty = t := by
  cases t <;> rfl

@[simp] theorem restrict_join (keep : α → Bool) (s t : Tree α) :
    restrict keep (join s t) = join (restrict keep s) (restrict keep t) := by
  cases t with
  | empty => simp only [join_empty_right, restrict]
  | leaf a => cases s <;> rfl
  | fork l r => cases s <;> rfl

@[simp] theorem restrict_comb (keep : α → Bool) (xs : List α) :
    restrict keep (comb xs) = comb (xs.filter keep) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [comb, restrict_join, restrict]
      cases h : keep a <;> simp [comb, h, ih, join]

@[simp] theorem restrict_all (t : Tree α) (h : Valid t) :
    restrict (fun _ => true) t = t := by
  induction t with
  | empty => rfl
  | leaf a => rfl
  | fork s t ihs iht =>
      rcases h with ⟨hs, ht, hvs, hvt, _⟩
      rw [restrict, ihs hvs, iht hvt]
      cases s <;> cases t <;> simp_all [join]

@[simp] theorem flip_same (x : α) (b : α → Bool) : flip x b x = !(b x) := by
  simp [flip]

@[simp] theorem flip_other (x y : α) (b : α → Bool) (h : y ≠ x) :
    flip x b y = b y := by simp [flip, h]

theorem flip_twice (x : α) (b : α → Bool) : flip x (flip x b) = b := by
  funext y
  by_cases h : y = x
  · subst y; simp
  · simp [h]

theorem restrict_bicomb_flip (c d : List α) (b keep : α → Bool)
    (x : α) (hx : keep x = false) :
    restrict keep (bicomb c d (flip x b)) = restrict keep (bicomb c d b) := by
  have hf : ∀ l : List α,
      (l.filter (flip x b)).filter keep = (l.filter b).filter keep := by
    intro l
    simp only [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases h : y = x
    · subst y; simp [hx]
    · simp [h]
  have hg : ∀ l : List α,
      (l.filter (fun y => !(flip x b y))).filter keep =
        (l.filter (fun y => !(b y))).filter keep := by
    intro l
    simp only [List.filter_filter]
    apply List.filter_congr
    intro y _
    by_cases h : y = x
    · subst y; simp [hx]
    · simp [h]
  simp only [bicomb, restrict_join, restrict_comb, hf, hg]

theorem nontrivial_ne_singleton {C : Finset α} (hC : 2 ≤ C.card) (a : α) :
    C ≠ {a} := by
  intro h
  subst C
  simp at hC

theorem clade_comb_cons {C : Finset α} (hC : 2 ≤ C.card) (a : α) (xs : List α) :
    Clade C (comb (a :: xs)) ↔ C = (a :: xs).toFinset ∨ Clade C (comb xs) := by
  rw [comb, clade_join C (Finset.card_pos.mp (by omega)), leaves_comb]
  simp [leaves, Clade, nontrivial_ne_singleton hC a]

theorem clade_comb_suffix {C : Finset α} (hC : 2 ≤ C.card) (p q : List α)
    (hq : Clade C (comb q)) : Clade C (comb (p ++ q)) := by
  induction p with
  | nil => simpa using hq
  | cons a p ih => exact (clade_comb_cons hC a (p ++ q)).mpr (Or.inr ih)

theorem no_clade_comb_tail {C : Finset α} (hC : 2 ≤ C.card) (p q : List α)
    (hq : q ≠ []) (hd : Disjoint C q.toFinset) : ¬Clade C (comb (p ++ q)) := by
  induction p with
  | nil =>
      intro h
      have hc : C ⊆ q.toFinset := by simpa using clade_subset h
      have he : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro x hx
        exact Finset.disjoint_left.mp hd hx (hc hx))
      simp [he] at hC
  | cons a p ih =>
      rw [List.cons_append, clade_comb_cons hC]
      rintro (h | h)
      · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil q hq
        have hzC : z ∈ C := by rw [h]; simp [hz]
        exact Finset.disjoint_left.mp hd hzC (by simpa using hz)
      · exact ih h

theorem clade_two_blocks_left {C : Finset α} (hC : 2 ≤ C.card) (a b : List α)
    (ha : a.toFinset ⊆ C) (hb : Disjoint C b.toFinset) :
    Clade C (comb (a ++ b)) ↔ a.toFinset = C ∧ b = [] := by
  constructor
  · intro h
    have he : b = [] := by
      by_contra hn
      exact no_clade_comb_tail hC a b hn hb h
    subst b
    refine ⟨Finset.Subset.antisymm ha ?_, rfl⟩
    simpa using clade_subset h
  · rintro ⟨ha, rfl⟩
    have hn : comb a ≠ Tree.empty := by
      intro he
      have hz := congrArg leaves he
      simp [ha, leaves] at hz
      simp [hz] at hC
    simpa [ha] using full_clade (comb a) hn

theorem clade_two_blocks_right {C : Finset α} (hC : 2 ≤ C.card) (a b : List α)
    (ha : a.toFinset ⊆ C) (hb : Disjoint C b.toFinset) :
    Clade C (comb (b ++ a)) ↔ a.toFinset = C := by
  constructor
  · intro h
    apply Finset.Subset.antisymm ha
    intro x hx
    have ht := clade_subset h hx
    simp only [leaves_comb, List.toFinset_append, Finset.mem_union] at ht
    rcases ht with ht | ht
    · exact False.elim (Finset.disjoint_left.mp hb hx ht)
    · exact ht
  · intro h
    apply clade_comb_suffix hC b a
    have hn : comb a ≠ Tree.empty := by
      intro he
      have hz := congrArg leaves he
      simp [h, leaves] at hz
      simp [hz] at hC
    simpa [h] using full_clade (comb a) hn

/-- The genuine phylogenetic event reduces to one isolated mask plus one subcube. -/
theorem bicomb_clade_rule (c d : List α) (b : α → Bool)
    (hc : 2 ≤ c.toFinset.card) (hd : d ≠ []) (hcd : List.Disjoint c d) :
    Clade c.toFinset (bicomb c d b) ↔
      ((∀ x ∈ c, b x = true) ∧ (∀ x ∈ d, b x = false)) ∨
      (∀ x ∈ c, b x = false) := by
  have hcn : c.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  have hdis : Disjoint c.toFinset d.toFinset := by
    simpa only [Finset.disjoint_left, List.mem_toFinset, List.disjoint_left] using hcd
  have hdne : d.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
    exact ⟨x, by simpa using hx⟩
  have hroot : c.toFinset ≠ (c ++ d).toFinset := by
    intro he
    obtain ⟨x, hx⟩ := hdne
    exact Finset.disjoint_left.mp hdis
      (by rw [he]; simp only [List.toFinset_append]; exact Finset.mem_union_right _ hx) hx
  have hsub (f : α → Bool) : (c.filter f).toFinset ⊆ c.toFinset := by
    intro x hx; simpa only [List.mem_toFinset] using (List.mem_filter.mp
      (by simpa only [List.mem_toFinset] using hx)).1
  have hdf (f : α → Bool) : Disjoint c.toFinset (d.filter f).toFinset := by
    apply hdis.mono_right
    intro x hx
    simp only [List.mem_toFinset, List.mem_filter] at hx ⊢
    exact hx.1
  have heq (f : α → Bool) : (c.filter f).toFinset = c.toFinset ↔ ∀ x ∈ c, f x = true := by
    constructor
    · intro h x hx
      have hh : x ∈ (c.filter f).toFinset := by rw [h]; simpa using hx
      simpa only [List.mem_toFinset, List.mem_filter] using (List.mem_filter.mp
        (by simpa only [List.mem_toFinset] using hh)).2
    · intro h
      rw [List.filter_eq_self.mpr h]
  have hempty (f : α → Bool) : d.filter f = [] ↔ ∀ x ∈ d, f x = false := by
    simp [List.filter_eq_nil_iff]
  rw [bicomb, clade_join _ hcn]
  have hleaves := leaves_bicomb c d b
  simp only [bicomb, leaves_join] at hleaves
  rw [hleaves]
  simp only [hroot, false_or, List.filter_append]
  rw [clade_two_blocks_left hc _ _ (hsub b) (hdf b),
    clade_two_blocks_right hc _ _ (hsub (fun x => !(b x))) (hdf (fun x => !(b x))),
    heq, hempty, heq]
  simp

end CompleteCoverage
