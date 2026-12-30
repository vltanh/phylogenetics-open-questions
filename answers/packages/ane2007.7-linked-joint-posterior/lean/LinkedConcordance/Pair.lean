module

public import LinkedConcordance.Process
public import LinkedConcordance.PairDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p k : ℕ}

/-- `lem:characters` A double flip tests whether the parities differ. -/
theorem paired_mutation (j j' : Fin k) (s : Finset (Samples n)) (a : Mask n k) :
    1 - character a (doubleMark j j' s) =
      if (s ∩ a j).card % 2 = (s ∩ a j').card % 2 then 0 else 2 := by
  rw [doubleMark, shift_char]
  have h := mutation_char j s a
  have h' := mutation_char j' s a
  rcases Nat.mod_two_eq_zero_or_one (s ∩ a j).card with e | e <;>
    rcases Nat.mod_two_eq_zero_or_one (s ∩ a j').card with e' | e' <;>
      norm_num [e, e'] at h h' ⊢ <;> nlinarith

/-- `prop:hazard` Each initial block has the assigned population. -/
theorem initial_labels (label : Samples n → Fin p) (m : ℕ) :
    stationed (start label m) label := by
  intro b hb l i hi
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
  exact congrArg label (Finset.mem_singleton.mp hi).symm

/-- `prop:hazard` Population labels compose across a speciation boundary. -/
theorem boundary_labels (s : State n m p) (label : Samples n → Fin p)
    (h : stationed s label) (φ : Fin p → Fin p) :
    stationed (s.relabel φ) (φ ∘ label) := by
  intro b hb l i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
  exact congrArg φ (h x hx l i hi)

/-- `prop:hazard` Within-population events preserve the locations of the sampled descendants. -/
theorem event_labels (r : Rates m p k) (same : ∀ x y, 0 < r.coal x y → x = y)
    (u : World n m p) (label : Samples n → Fin p) (h : stationed u.val label)
    (e : Event n m p) (he : allowed u e) (hr : 0 < r.intensity e) :
    stationed (nextState u.val e) label := by
  intro b hb l i hi
  cases e with
  | coal x y =>
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact h x he.1 l i hi
      · have hr' : 0 < r.coal x.population y.population / 2 := hr
        exact (same _ _ (by linarith : 0 < r.coal x.population y.population)).trans (h y he.2.1 l i hi)
    · exact h b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)) l i hi
  | cross x d =>
    rcases Finset.mem_insert.mp hb with rfl | hb
    · by_cases ht : l < d <;> simp [Chromosome.left, ht] at hi
      exact h x he.1 l i hi
    rcases Finset.mem_insert.mp hb with rfl | hb
    · by_cases ht : d ≤ l <;> simp [Chromosome.right, ht] at hi
      exact h x he.1 l i hi
    exact h b (Finset.mem_of_mem_erase hb) l i hi

/-- `prop:hazard` Two leaves together at a locus stay together there. -/
theorem joined_persists (s : State n m p) (l : Loci m) (i j : Samples n)
    (h : joined s l i j) (e : Event n m p) : joined (nextState s e) l i j := by
  obtain ⟨b,hb,hi,hj⟩ := h
  cases e with
  | coal a c =>
    by_cases ha : b = a
    · subst b
      exact ⟨a.join c, Finset.mem_insert_self _ _, Finset.mem_union_left _ hi,
        Finset.mem_union_left _ hj⟩
    by_cases hc : b = c
    · subst b
      exact ⟨a.join c, Finset.mem_insert_self _ _, Finset.mem_union_right _ hi,
        Finset.mem_union_right _ hj⟩
    exact ⟨b, by simp [nextState, State.merge, hb, ha, hc], hi, hj⟩
  | cross a d =>
    by_cases ha : b = a
    · subst b
      by_cases hd : l < d
      · exact ⟨a.left d, Finset.mem_insert_self _ _, by simp [Chromosome.left,hd,hi],
          by simp [Chromosome.left,hd,hj]⟩
      · exact ⟨a.right d, by simp [nextState, State.split],
          by simp [Chromosome.right,not_lt.mp hd,hi], by simp [Chromosome.right,not_lt.mp hd,hj]⟩
    exact ⟨b, by simp [nextState, State.split, hb, ha], hi, hj⟩

lemma causing_event (u : World n m p) (l : Loci m) (i j : Samples n)
    (a b : Chromosome n m p) (ha : a ∈ u.val.chromosomes) (hb : b ∈ u.val.chromosomes)
    (hi : i ∈ a.descendants l) (hj : j ∈ b.descendants l) (h : ¬joined u.val l i j)
    (e : Event n m p) :
    allowed u e ∧ joined (nextState u.val e) l i j ↔
      e = .coal a b ∨ e = .coal b a := by
  have hne : a ≠ b := by
    rintro rfl
    exact h ⟨a,ha,hi,hj⟩
  constructor
  · rintro ⟨he,x,hx,hxi,hxj⟩
    cases e with
    | coal d f =>
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_union.mp hxi with hxi | hxi <;>
          rcases Finset.mem_union.mp hxj with hxj | hxj
        · exact False.elim (h ⟨d,he.1,hxi,hxj⟩)
        · exact Or.inl (congrArg₂ Event.coal
            ((u.property.2 l i).unique ⟨he.1,hxi⟩ ⟨ha,hi⟩)
            ((u.property.2 l j).unique ⟨he.2.1,hxj⟩ ⟨hb,hj⟩))
        · exact Or.inr (congrArg₂ Event.coal
            ((u.property.2 l j).unique ⟨he.1,hxj⟩ ⟨hb,hj⟩)
            ((u.property.2 l i).unique ⟨he.2.1,hxi⟩ ⟨ha,hi⟩))
        · exact False.elim (h ⟨f,he.2.1,hxi,hxj⟩)
      · exact False.elim (h ⟨x,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),hxi,hxj⟩)
    | cross b d =>
      rcases Finset.mem_insert.mp hx with rfl | hx
      · by_cases ht : l < d <;> simp [Chromosome.left, ht] at hxi hxj
        exact False.elim (h ⟨b,he.1,hxi,hxj⟩)
      rcases Finset.mem_insert.mp hx with rfl | hx
      · by_cases ht : d ≤ l <;> simp [Chromosome.right, ht] at hxi hxj
        exact False.elim (h ⟨b,he.1,hxi,hxj⟩)
      exact False.elim (h ⟨x,Finset.mem_of_mem_erase hx,hxi,hxj⟩)
  · rintro (rfl | rfl)
    · exact ⟨⟨ha,hb,hne⟩, a.join b, Finset.mem_insert_self _ _,
        Finset.mem_union_left _ hi, Finset.mem_union_right _ hj⟩
    · exact ⟨⟨hb,ha,hne.symm⟩, b.join a, Finset.mem_insert_self _ _,
        Finset.mem_union_right _ hi, Finset.mem_union_left _ hj⟩

/-- `prop:hazard` The designated pair is joined at the corresponding pair rate. -/
theorem pair_rate (r : Rates m p k) (u : World n m p) (labels : Samples n → Fin p)
    (hp : stationed u.val labels) (l : Loci m) (i j : Samples n) (h : ¬joined u.val l i j) :
    ∑ e, (if allowed u e ∧ joined (nextState u.val e) l i j then r.intensity e else 0) =
      (r.coal (labels i) (labels j) + r.coal (labels j) (labels i)) / 2 := by
  obtain ⟨a, ha, hi⟩ := (u.property.2 l i).exists
  obtain ⟨b, hb, hj⟩ := (u.property.2 l j).exists
  have hne : a ≠ b := by
    rintro rfl
    exact h ⟨a,ha,hi,hj⟩
  have he (e : Event n m p) :
      (if allowed u e ∧ joined (nextState u.val e) l i j then r.intensity e else 0) =
      (if e = .coal a b then r.intensity e else 0) +
        (if e = .coal b a then r.intensity e else 0) := by
    simp only [causing_event u l i j a b ha hb hi hj h]
    by_cases he : e = .coal a b
    · subst e; simp [hne]
    · simp [he]
  simp only [he, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  simp only [Rates.intensity, hp a ha l i hi, hp b hb l j hj, add_div]

end LinkedConcordance
