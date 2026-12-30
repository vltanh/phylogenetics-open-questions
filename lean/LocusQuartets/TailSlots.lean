module

public import LocusQuartets.Tail

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Slots

/-- Each live locus lineage is recorded by the set of extant species below
its current branch. Several lineages can have the same set. -/
abbrev Population (d : ℕ) := List (Finset (Fin d))

/-- The proposal index advances on a birth, a loss or an inactive slot.
Speciation partitions the descendant set without using a proposal. -/
inductive Reachable (d : ℕ) : ℕ → Population d → Prop where
  | root (hd : 0 < d) : Reachable d 0 [Finset.univ]
  | split {k : ℕ} {l r : Population d} {a b : Finset (Fin d)}
      (prev : Reachable d k (l ++ (a ∪ b) :: r)) (ha : a.Nonempty) (hb : b.Nonempty)
      (hd : Disjoint a b) : Reachable d k (l ++ a :: b :: r)
  | birth {k : ℕ} {l r : Population d} {a : Finset (Fin d)}
      (prev : Reachable d k (l ++ a :: r)) : Reachable d (k+1) (l ++ a :: a :: r)
  | loss {k : ℕ} {l r : Population d} {a : Finset (Fin d)}
      (prev : Reachable d k (l ++ a :: r)) : Reachable d (k+1) (l ++ r)
  | inactive {k : ℕ} {l : Population d}
      (prev : Reachable d k l) : Reachable d (k+1) l

variable {d k m n : ℕ} {l : Population d}

/-- Number of surviving lineages ancestral to copies in a given species. -/
def copies (i : Fin d) (l : Population d) : ℕ :=
  l.countP (fun a => decide (i ∈ a))

theorem Reachable.live (h : Reachable d k l) : ∀ a ∈ l, a.Nonempty := by
  induction h with
  | root hd =>
    exact List.forall_mem_cons.mpr
      ⟨⟨⟨0, hd⟩, Finset.mem_univ _⟩, by simp⟩
  | split _ ha hb _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons] at ih ⊢
    exact ⟨ih.1, ha, hb, ih.2.2⟩
  | birth _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons] at ih ⊢
    exact ⟨ih.1, ih.2.1, ih.2⟩
  | loss _ ih =>
    simp only [List.forall_mem_append, List.forall_mem_cons] at ih ⊢
    exact ⟨ih.1, ih.2.2⟩
  | inactive _ ih => exact ih

theorem Reachable.copies_le (h : Reachable d k l) (i : Fin d) : copies i l ≤ k + 1 := by
  induction h with
  | root _ => simp [copies]
  | @split k a b u v _ _ _ hd ih =>
    by_cases hu : i ∈ u
    · have hv := Finset.disjoint_left.mp hd hu
      simpa [copies, List.countP_append, List.countP_cons, hu, hv] using ih
    · simpa [copies, List.countP_append, List.countP_cons, hu] using ih
  | birth _ ih =>
    simp only [copies, List.countP_append, List.countP_cons] at ih ⊢
    split_ifs at ih ⊢ <;> omega
  | loss _ ih =>
    simp only [copies, List.countP_append, List.countP_cons] at ih ⊢
    omega
  | inactive _ ih => omega

private theorem count_species (h : ∀ a ∈ l, a.Nonempty) :
    l.length ≤ ∑ i : Fin d, copies i l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp h
    have step (i : Fin d) :
        copies i (a :: l) = copies i l + if i ∈ a then 1 else 0 := by
      simp [copies, List.countP_cons]
    simp only [List.length_cons, step, Finset.sum_add_distrib, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    exact Nat.add_le_add (ih hl) (Finset.card_pos.mpr ha)

theorem Reachable.slots (h : Reachable d k l) : l.length ≤ d * (k+1) := by
  refine (count_species h.live).trans ?_
  simpa using Finset.univ.sum_le_card_nsmul (fun i => copies i l) (k+1)
    (fun i _ => h.copies_le i)

def Reachable.assignment (h : Reachable d k l) : Fin l.length ↪ Fin (d * (k+1)) :=
  Fin.castLEEmb h.slots

theorem Reachable.copy_product (h : Reachable d k l) (s : Finset (Fin d)) :
    (∏ i ∈ s, copies i l) ≤ (k+1)^s.card := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => h.copies_le i)

/-- Both the score counting copy choices and its quotient by anchor classes
are bounded by the number of possible choices. -/
theorem Reachable.focal_bound (h : Reachable d k l) {s : Finset (Fin d)} (hs : s.card = 4)
    {a b : ℕ} (ha : a ≤ ∏ i ∈ s, copies i l) (hb : b ≤ ∏ i ∈ s, copies i l) :
    |(a : ℝ) - b| ≤ (k+1 : ℝ)^4 := by
  have hp := h.copy_product s
  rw [hs] at hp
  have a' : (a : ℝ) ≤ (k+1 : ℝ)^4 := by exact_mod_cast ha.trans hp
  have b' : (b : ℝ) ≤ (k+1 : ℝ)^4 := by exact_mod_cast hb.trans hp
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans a',
    (sub_le_self _ (by positivity)).trans b'⟩

/-- Inactive slots have zero effect. -/
def effect (e : Fin m ↪ Fin n) (f : Fin m → ℝ) (slot : Fin n) : ℝ :=
  if h : slot ∈ Finset.univ.map e then f (Classical.choose (Finset.mem_map.mp h)) else 0

theorem effect_sum (e : Fin m ↪ Fin n) (f : Fin m → ℝ) :
    ∑ j, effect e f j = ∑ i, f i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
    (show ∀ j ∈ Finset.univ, j ∉ Finset.univ.map e → effect e f j = 0 from
      fun j _ h => dite_eq_right h), Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : e i ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨i, hi, rfl⟩
  rw [effect, dite_eq_left h]
  exact congrArg f (e.injective (Classical.choose_spec (Finset.mem_map.mp h)).2)

/-- Multiplying the average effect of a uniform slot and event type by the
proposal clock gives rate `b` for each birth and `c` for each loss. -/
theorem thinning (e : Fin m ↪ Fin n) (hn : 0 < n) {b c : ℝ} (hr : 0 < b+c)
    (birth loss : Fin m → ℝ) :
    (n * (b+c)) * ((∑ j, (b/(b+c) * effect e birth j + c/(b+c) * effect e loss j)) / n) =
      ∑ i, (b * birth i + c * loss i) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, effect_sum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hr' := hr.ne'
  field_simp

end LocusQuartets.Slots
