import ClosedSets.Reduction

namespace ClosedSets
variable {α : Type*} [DecidableEq α]

theorem dense_mono (U : Finset α) {R S : Finset (Triplet α)}
    (hRS : R ⊆ S) (h : Dense U R) : Dense U S := by
  intro a ha b hb c hc hab hac hbc
  obtain ⟨t, ht, hs⟩ := h a ha b hb c hc hab hac hbc
  exact ⟨t, hRS ht, hs⟩

theorem valid_insert (U : Finset α) (R : Finset (Triplet α)) (t : Triplet α)
    (hR : Valid U R) (ht : distinct t ∧ support t ⊆ U) :
    Valid U (insert t R) := by
  intro u hu
  rcases Finset.mem_insert.mp hu with h | h
  · subst u
    exact ht
  · exact hR u h

/-- Paper Lemma 4.1(a): changing only an unread mask is invisible. -/
theorem agreesOn_insert_of_unqueried (Q : Finset (Finset α))
    (R : Finset (Triplet α)) (t : Triplet α) (h : support t ∉ Q) :
    AgreesOn Q R (insert t R) := by
  intro u hu
  constructor
  · exact Finset.mem_insert_of_mem
  · intro hmem
    rcases Finset.mem_insert.mp hmem with heq | hin
    · subst u
      exact False.elim (h hu)
    · exact hin

/-- Paper Lemma 4.1(b): a single crossing star destroys closedness. -/
theorem not_closed_insert_star (R : Finset (Triplet α)) (A : Finset α)
    (a b c : α) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) :
    ¬Closed (insert (Triplet.star a b c) R) A := by
  intro h
  have ht := h (Triplet.star a b c) (Finset.mem_insert_self _ _)
  exact hc (ht.2.2 ha hb)

/-- Paper Theorem 4.2: every crossing support must occur in an exact transcript. -/
theorem every_crossing_probe (U : Finset α) (R : Finset (Triplet α))
    (A : Finset α) (Q : Finset (Finset α))
    (hd : Dense U R) (hv : Valid U R) (hclosed : Closed R A)
    (hdet : DeterminesClosed U R A Q)
    (a b c : α) (haU : a ∈ U) (hbU : b ∈ U) (hcU : c ∈ U)
    (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) :
    {a, b, c} ∈ Q := by
  by_contra hq
  have hac : a ≠ c := by
    intro h
    exact hc (h ▸ ha)
  have hbc : b ≠ c := by
    intro h
    exact hc (h ▸ hb)
  have ht : distinct (Triplet.star a b c) ∧
      support (Triplet.star a b c) ⊆ U := by
    refine ⟨⟨hab, hac, hbc⟩, ?_⟩
    intro x hx
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> subst x <;> assumption
  have hd' : Dense U (insert (Triplet.star a b c) R) :=
    dense_mono U (by intro t ht; exact Finset.mem_insert_of_mem ht) hd
  have hv' := valid_insert U R (Triplet.star a b c) hv ht
  have hagree := agreesOn_insert_of_unqueried Q R (Triplet.star a b c) hq
  have hnew := (hdet (insert (Triplet.star a b c) R) hd' hv' hagree).mp hclosed
  exact not_closed_insert_star R A a b c ha hb hc hnew

/-- Paper Lemma 4.3: different two-plus-one choices give different supports. -/
theorem crossings_card (A B : Finset α) (hd : Disjoint A B) :
    (crossings A B).card = A.card.choose 2 * B.card := by
  have hinj : Set.InjOn (fun pc : Finset α × α => insert pc.2 pc.1)
      ↑((A.powersetCard 2).product B) := by
    intro p hp q hq heq
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp hq
    have hpSub := (Finset.mem_powersetCard.mp hpA).1
    have hqSub := (Finset.mem_powersetCard.mp hqA).1
    change insert p.2 p.1 = insert q.2 q.1 at heq
    have hlast : p.2 = q.2 := by
      have hm : p.2 ∈ insert q.2 q.1 := by
        rw [← heq]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact False.elim ((Finset.disjoint_left.mp hd) (hqSub h) hpB)
    have hnp : p.2 ∉ p.1 := by
      intro h
      exact (Finset.disjoint_left.mp hd) (hpSub h) hpB
    have hnq : p.2 ∉ q.1 := by
      intro h
      exact (Finset.disjoint_left.mp hd) (hqSub h) hpB
    have herase := congrArg (fun s : Finset α => s.erase p.2) heq
    have hfirst : p.1 = q.1 := by
      simpa [← hlast, hnp, hnq] using herase
    exact Prod.ext hfirst hlast
  calc
    (crossings A B).card = ((A.powersetCard 2).product B).card :=
      Finset.card_image_iff.mpr hinj
    _ = (A.powersetCard 2).card * B.card := Finset.card_product _ _
    _ = A.card.choose 2 * B.card := by rw [Finset.card_powersetCard]

/-- Paper Theorem 4.4: exact finite query lower bound, with arbitrary side sizes. -/
theorem crossing_probe_lower_bound (U A B : Finset α)
    (R : Finset (Triplet α)) (Q : Finset (Finset α))
    (hA : A ⊆ U) (hB : B ⊆ U) (hAB : Disjoint A B)
    (hd : Dense U R) (hv : Valid U R) (hclosed : Closed R A)
    (hdet : DeterminesClosed U R A Q) :
    A.card.choose 2 * B.card ≤ Q.card := by
  have hsub : crossings A B ⊆ Q := by
    intro s hs
    obtain ⟨⟨p, c⟩, hpc, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp, hcB⟩ := Finset.mem_product.mp hpc
    obtain ⟨hpA, hp2⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, hpEq⟩ := Finset.card_eq_two.mp hp2
    change p = {a, b} at hpEq
    subst p
    have ha : a ∈ A := hpA (by simp)
    have hb : b ∈ A := hpA (by simp)
    have hc : c ∉ A := by
      intro hcA
      exact (Finset.disjoint_left.mp hAB) hcA hcB
    have hprobe := every_crossing_probe U R A Q hd hv hclosed hdet a b c
      (hA ha) (hA hb) (hB hcB) hab ha hb hc
    have heq : insert c ({a, b} : Finset α) = {a, b, c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    change insert c ({a, b} : Finset α) ∈ Q
    rw [heq]
    exact hprobe
  calc
    A.card.choose 2 * B.card = (crossings A B).card := (crossings_card A B hAB).symm
    _ ≤ Q.card := Finset.card_le_card hsub

theorem chooseCompatible_compatible (A : Finset α) (a b c : α) :
    compatible A (chooseCompatible A a b c) := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
    simp [chooseCompatible, compatible, ha, hb, hc]

theorem chooseCompatible_support (A : Finset α) (a b c : α) :
    support (chooseCompatible A a b c) = {a, b, c} := by
  unfold chooseCompatible
  split
  · rfl
  · split
    · ext x
      simp only [support, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · ext x
      simp only [support, Finset.mem_insert, Finset.mem_singleton]
      tauto

theorem chooseCompatible_distinct (A : Finset α) (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    distinct (chooseCompatible A a b c) := by
  unfold chooseCompatible
  split
  · exact ⟨hab, hac, hbc⟩
  · split
    · exact ⟨hac, hab, Ne.symm hbc⟩
    · exact ⟨hbc, Ne.symm hab, Ne.symm hac⟩

theorem baseline_closed (U A : Finset α) : Closed (baseline U A) A := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  exact chooseCompatible_compatible A q.1 q.2.1 q.2.2

theorem baseline_valid (U A : Finset α) : Valid U (baseline U A) := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hqU, hqNe⟩ := Finset.mem_filter.mp hq
  obtain ⟨haU, hbcU⟩ := Finset.mem_product.mp hqU
  obtain ⟨hbU, hcU⟩ := Finset.mem_product.mp hbcU
  refine ⟨chooseCompatible_distinct A q.1 q.2.1 q.2.2 hqNe.1 hqNe.2.1 hqNe.2.2, ?_⟩
  rw [chooseCompatible_support]
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h <;> subst x <;> assumption

theorem baseline_dense (U A : Finset α) : Dense U (baseline U A) := by
  intro a ha b hb c hc hab hac hbc
  refine ⟨chooseCompatible A a b c, ?_, chooseCompatible_support A a b c⟩
  apply Finset.mem_image.mpr
  refine ⟨(a, (b, c)), ?_, rfl⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩,
      hab, hac, hbc⟩

/-- Paper Corollary 4.5: the lower bound has dense valid instances for all sizes. -/
theorem dense_hard_family (A B : Finset α) (hAB : Disjoint A B) :
    ∃ R : Finset (Triplet α), Valid (A ∪ B) R ∧ Dense (A ∪ B) R ∧ Closed R A ∧
      ∀ Q : Finset (Finset α), DeterminesClosed (A ∪ B) R A Q →
        A.card.choose 2 * B.card ≤ Q.card := by
  refine ⟨baseline (A ∪ B) A, baseline_valid _ _, baseline_dense _ _,
    baseline_closed _ _, ?_⟩
  intro Q hQ
  exact crossing_probe_lower_bound (A ∪ B) A B (baseline (A ∪ B) A) Q
    Finset.subset_union_left Finset.subset_union_right hAB
    (baseline_dense _ _) (baseline_valid _ _) (baseline_closed _ _) hQ

end ClosedSets
