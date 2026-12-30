module

public import LinkedConcordance.StateDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p : ℕ} {s : State n m p} {b c : Chromosome n m p}

/-- `prop:states` A fully linked sample gives a partition at every locus. -/
theorem valid_start (label : Samples n → Fin p) (hm : 0 < m) :
    (start label m).Valid := by
  constructor
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨⟨0, hm⟩, i, Finset.mem_singleton_self i⟩
  · intro l i
    refine ⟨⟨label i, fun _ => {i}⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_singleton_self i⟩, ?_⟩
    rintro b ⟨hb, hi⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_singleton.mp hi) ▸ rfl

/-- `prop:states` Each chromosome owns a sample at some locus. -/
theorem chromosome_bound (hs : s.Valid) : s.chromosomes.card ≤ n * m := by
  have h (x : Samples n × Loci m) : ∃ b : s.chromosomes, x.1 ∈ b.val.descendants x.2 := by
    obtain ⟨b, hb, hi⟩ := (hs.2 x.2 x.1).exists
    exact ⟨⟨b,hb⟩, hi⟩
  choose f hf using h
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨l, i, hi⟩ := hs.1 b.val b.property
    exact ⟨(i,l), Subtype.ext ((hs.2 l i).unique
      ⟨(f (i,l)).property, hf (i,l)⟩ ⟨b.property, hi⟩)⟩
  simpa [Fintype.card_prod, Samples, Loci] using Fintype.card_le_of_surjective f onto

/-- `prop:states` Population relabelling preserves validity and chromosome count. -/
theorem valid_boundary (hs : s.Valid) (φ : Fin p → Fin p) :
    (s.relabel φ).Valid ∧ (s.relabel φ).chromosomes.card = s.chromosomes.card := by
  constructor
  · constructor
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact hs.1 a ha
    · intro l i
      obtain ⟨a, ⟨ha, hi⟩, huniq⟩ := hs.2 l i
      refine ⟨a.relabel φ, ⟨Finset.mem_image_of_mem _ ha, hi⟩, ?_⟩
      rintro d ⟨hd, hid⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      exact congrArg (fun x : Chromosome n m p => x.relabel φ) (huniq c ⟨hc,hid⟩)
  · apply Finset.card_image_iff.mpr
    intro a ha d hd he
    obtain ⟨l, i, hi⟩ := hs.1 a ha
    have h : a.descendants l = d.descendants l := congrArg (fun x => x.descendants l) he
    exact (hs.2 l i).unique ⟨ha,hi⟩ ⟨hd, h ▸ hi⟩

lemma unique_image {A : Type*} {P R : A → Prop} (f : A → A)
    (hp : ∃! x, P x) (hmap : ∀ x, P x → R (f x))
    (hpre : ∀ y, R y → ∃ x, P x ∧ f x = y) : ∃! y, R y := by
  obtain ⟨x, hx, hu⟩ := hp
  refine ⟨f x, hmap x hx, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hpre y hy
  exact congrArg f (hu z hz)

/-- `prop:states` An ordered pair merges to a valid state with lower rank and larger or equal records. -/
theorem valid_merge (hs : s.Valid) (hb : b ∈ s.chromosomes) (hc : c ∈ s.chromosomes)
    (hne : b ≠ c) :
    (s.merge b c).Valid ∧ (s.merge b c).chromosomes.card < s.chromosomes.card ∧
      ∀ l, s.recorded l ⊆ (s.merge b c).recorded l := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · obtain ⟨l, i, hi⟩ := hs.1 b hb
      exact ⟨l, i, Finset.mem_union_left _ hi⟩
    · exact hs.1 a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  · intro l i
    let f (x : Chromosome n m p) := if x = b ∨ x = c then b.join c else x
    apply unique_image f (hs.2 l i)
    · rintro x ⟨hx, hi⟩
      by_cases be : x = b
      · subst x
        exact ⟨by simp [f, State.merge], by simpa [f, Chromosome.join] using
          (Finset.mem_union_left (c.descendants l) hi)⟩
      by_cases ce : x = c
      · subst x
        exact ⟨by simp [f, State.merge], by simpa [f, Chromosome.join] using
          (Finset.mem_union_right (b.descendants l) hi)⟩
      simpa [f, be, ce, State.merge, hx] using hi
    · rintro x ⟨hx, hi⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · rcases Finset.mem_union.mp hi with hi | hi
        · exact ⟨b, ⟨hb,hi⟩, by simp [f]⟩
        · exact ⟨c, ⟨hc,hi⟩, by simp [f]⟩
      · obtain ⟨hxc,hxb,hx'⟩ := (show x ≠ c ∧ x ≠ b ∧ x ∈ s.chromosomes by
          simpa using h)
        exact ⟨x, ⟨hx',hi⟩, by simp [f, hxb, hxc]⟩
  · have h2 := Finset.one_lt_card.mpr ⟨b, hb, c, hc, hne⟩
    refine lt_of_le_of_lt (Finset.card_insert_le _ _) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hc⟩), Finset.card_erase_of_mem hb]
    omega
  · intro l
    dsimp [State.merge]
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

/-- `prop:states` A nonempty cut preserves all locus partitions. -/
theorem valid_split (hs : s.Valid) (hb : b ∈ s.chromosomes) (cut : Loci m)
    (hl : (b.left cut).carries) (hr : (b.right cut).carries) :
    (s.split b cut).Valid := by
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hl
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hr
    exact hs.1 a (Finset.mem_of_mem_erase ha)
  · intro l i
    let f (x : Chromosome n m p) :=
      if x = b then (if l < cut then b.left cut else b.right cut) else x
    apply unique_image f (hs.2 l i)
    · rintro x ⟨hx, hi⟩
      by_cases be : x = b
      · subst x
        by_cases h : l < cut
        · simp [f, State.split, h, Chromosome.left, hi]
        · simp [f, State.split, h, Chromosome.right, not_lt.mp h, hi]
      simpa [f, be, State.split, hx] using hi
    · rintro x ⟨hx, hi⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · obtain ⟨he, hi⟩ := show l < cut ∧ i ∈ b.descendants l by
          by_cases h : l < cut <;> simp_all [Chromosome.left]
        exact ⟨b, ⟨hb,hi⟩, by simp [f, he]⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · obtain ⟨he, hi⟩ := show cut ≤ l ∧ i ∈ b.descendants l by
          by_cases h : cut ≤ l <;> simp_all [Chromosome.right]
        exact ⟨b, ⟨hb,hi⟩, by simp [f, not_lt.mpr he]⟩
      exact ⟨x, ⟨Finset.mem_of_mem_erase h,hi⟩, by simp [f, (Finset.mem_erase.mp h).1]⟩

/-- `prop:estimation` Canonical sides identify complementary splits. -/
theorem canonical_split (i : Fin n) (A B : Finset (Fin n)) :
    splitSide i A = splitSide i B ↔ A = B ∨ A = Bᶜ := by
  constructor
  · unfold splitSide
    split <;> split <;> intro h
    · exact Or.inl (compl_injective h)
    · exact Or.inr (by rw [← h, compl_compl])
    · exact Or.inr h
    · exact Or.inl h
  · rintro (rfl | rfl)
    · rfl
    · simp [splitSide, ite_not]

end LinkedConcordance
