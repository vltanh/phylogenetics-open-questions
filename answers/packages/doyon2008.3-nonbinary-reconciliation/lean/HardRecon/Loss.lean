import HardRecon.Model

namespace HardRecon

/-- At a simultaneous speciation there is one immediate loss for each unused
daughter. Injectivity makes the subtraction exact, not truncated. -/
theorem missing_daughters {I B : Type*} [Fintype I] [DecidableEq B]
    (U : Finset B) (b : I → B) (hinj : Function.Injective b)
    (hb : ∀ i, b i ∈ U) :
    (U \ Finset.univ.image b).card = U.card - Fintype.card I ∧
      Fintype.card I ≤ U.card := by
  classical
  have hsub : Finset.univ.image b ⊆ U := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hb i
  have hc : (Finset.univ.image b).card = Fintype.card I := by
    rw [Finset.card_image_of_injective _ hinj]
    rfl
  exact ⟨by rw [Finset.card_sdiff_of_subset hsub, hc],
    by simpa [hc] using Finset.card_le_card hsub⟩

/-- A lineage passing through an unobserved species split uses one daughter. -/
theorem passage_daughters {B : Type*} [DecidableEq B] (U : Finset B)
    (b : B) (hb : b ∈ U) : (U \ {b}).card = U.card - 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hb)]
  simp

theorem speciation_losses (s : SpeciesTree) (p : Path) {n : ℕ}
    (b : Fin (n + 2) → Path) (hinj : Function.Injective b)
    (hb : ∀ i, b i ∈ s.children p) :
    (s.children p \ Finset.univ.image b).card = (s.children p).card - (n + 2) := by
  simpa using (missing_daughters (s.children p) b hinj hb).1

/-- Every chosen route has the same loss count: count the unused daughters,
not just the number of skipped species vertices. -/
theorem route_losses (s : SpeciesTree) (c d : Cell)
    (next : Path → Path)
    (hnext : ∀ p ∈ s.vertices.filter (between c d), next p ∈ s.children p) :
    (∑ p ∈ s.vertices.filter (between c d), (s.children p \ {next p}).card) =
      s.edgeLoss c d := by
  unfold SpeciesTree.edgeLoss
  apply Finset.sum_congr rfl
  intro p hp
  exact passage_daughters _ _ (hnext p hp)

/-- Every strict route interval has an actual next daughter in the supplied
finite prefix-closed species tree. No selector is supplied as an oracle. -/
theorem next_daughter_exists (s : SpeciesTree) {p q : Path}
    (hq : q ∈ s.vertices) (hpq : p <+: q) (hne : p ≠ q) :
    ∃ w, w ∈ s.children p ∧ w <+: q := by
  obtain ⟨r, hr⟩ := hpq
  cases r with
  | nil =>
      exact False.elim (hne (by simpa using hr))
  | cons a r =>
      refine ⟨p ++ [a], ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨s.prefix_closed (q := q) ?_ hq, ?_⟩
        · exact ⟨r, by simpa [List.append_assoc] using hr⟩
        · exact ⟨⟨[a], rfl⟩, by simp⟩
      · exact ⟨r, by simpa [List.append_assoc] using hr⟩

/-- Along one route, moving into its first daughter adds exactly deg(p)-1
losses. This is the algebraic factor behind the O(|G||S|) implementation. -/
theorem edgeLoss_first_daughter (s : SpeciesTree) {p w : Path} (d : Cell)
    (hp : p ∈ s.vertices) (hw : w ∈ s.children p) (hwd : w <+: d.path) :
    s.edgeLoss ⟨p, true⟩ d = (s.children p).card - 1 + s.edgeLoss ⟨w, true⟩ d := by
  classical
  have hwp : p <+: w := (Finset.mem_filter.mp hw).2.1
  have hwlen : w.length = p.length + 1 := (Finset.mem_filter.mp hw).2.2
  have hpne : p ≠ d.path := by
    intro heq
    have hlen := hwd.length_le
    simp only [← heq] at hlen
    omega
  have hnot : p ∉ s.vertices.filter (between ⟨w, true⟩ d) := by
    intro h
    have hpref := (Finset.mem_filter.mp h).2.1
    have hlen : w.length ≤ p.length := hpref.length_le
    omega
  have hset : s.vertices.filter (between ⟨p, true⟩ d) =
      insert p (s.vertices.filter (between ⟨w, true⟩ d)) := by
    ext q
    simp [between]
    constructor
    · rintro ⟨hq, hpq, hqd, hqne⟩
      by_cases heq : q = p
      · exact Or.inl heq
      · right
        have hlen : w.length ≤ q.length := by
          have hle := hpq.length_le
          have hn : p.length ≠ q.length := fun h => heq (hpq.eq_of_length h).symm
          omega
        exact ⟨hq, List.prefix_of_prefix_length_le hwd hqd hlen, hqd, hqne⟩
    · rintro (rfl | ⟨hq, hwq, hqd, hqne⟩)
      · exact ⟨hp, List.prefix_rfl, hwp.trans hwd, hpne⟩
      · exact ⟨hq, hwp.trans hwq, hqd, hqne⟩
  unfold SpeciesTree.edgeLoss
  rw [hset, Finset.sum_insert hnot]

end HardRecon
