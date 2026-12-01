module
public import CherryUncertainty.Refinements
@[expose] public section

namespace CherryUncertainty

theorem certificate_nonempty {t : Shape} {q : Profile} (h : Certificate t q) :
    1 ≤ q.singles + q.blocks := by
  induction h with
  | tip => simp [leafProfile]
  | cut hl hr ihl ihr => simp only [contract, merge]; omega
  | keep m hl hr hs ht ihl ihr => simp [close]

theorem certificate_frontier_bound {t : Shape} {q : Profile} (h : Certificate t q) :
    q.singles + q.blocks ≤ q.cost + 1 := by
  induction h with
  | tip => simp [leafProfile]
  | cut hl hr ihl ihr => simp only [contract, merge]; omega
  | keep m hl hr hs ht ihl ihr => simp [close]

theorem certificate_leaf_bound {t : Shape} {q : Profile} (h : Certificate t q) :
    2 * q.fixed + q.singles ≤ t.leaves := by
  induction h with
  | tip => simp [leafProfile, Shape.leaves]
  | cut hl hr ihl ihr => simp only [contract, merge, Shape.leaves]; omega
  | keep m hl hr hs ht ihl ihr =>
      have hm := macro_upper m
      simp only [close, merge, Shape.leaves]
      omega

theorem mem_choices (s t a : ℕ) : a ∈ choices s t ↔ Admissible s t a := by
  simp only [choices, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    exact ⟨by have := h.1; omega, h⟩

theorem mem_step (x y q : Profile) : q ∈ step x y ↔
    q = contract (merge x y) ∨
      ∃ a, Admissible (x.singles + y.singles) (x.blocks + y.blocks) a ∧
        q = close (merge x y) a := by
  simp only [step, Finset.mem_insert, Finset.mem_image, mem_choices]
  constructor
  · rintro (h | ⟨a, ha, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, hq.symm⟩
  · rintro (h | ⟨a, ha, hq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, hq.symm⟩

theorem mem_states_cost {k : ℕ} {t : Shape} {q : Profile} (h : q ∈ states k t) :
    q.cost ≤ k := by
  cases t with
  | tip =>
      have hq : q = leafProfile := by simpa [states] using h
      subst q
      simp [leafProfile]
  | fork l r => exact (Finset.mem_filter.mp h).2

theorem certificate_of_mem {k : ℕ} {t : Shape} {q : Profile}
    (h : q ∈ states k t) : Certificate t q := by
  induction t generalizing q with
  | tip =>
      have hq : q = leafProfile := by simpa [states] using h
      subst q
      exact Certificate.tip
  | fork l r ihl ihr =>
      simp only [states, Finset.mem_filter, Finset.mem_biUnion] at h
      obtain ⟨⟨x, hx, y, hy, hstep⟩, hcost⟩ := h
      have cx := ihl hx
      have cy := ihr hy
      rcases (mem_step x y q).mp hstep with hq | ⟨a, ha, hq⟩
      · subst q
        exact Certificate.cut cx cy
      · have hx1 := certificate_nonempty cx
        have hy1 := certificate_nonempty cy
        have hsize : 2 ≤ (x.singles + y.singles) + (x.blocks + y.blocks) := by omega
        obtain ⟨m, hs, ht, hc⟩ :=
          (refinement_iff _ _ a hsize).mpr ha
        subst q
        simpa only [hc] using Certificate.keep m cx cy hs ht

theorem mem_of_certificate {t : Shape} {q : Profile} (h : Certificate t q)
    (k : ℕ) (hk : q.cost ≤ k) : q ∈ states k t := by
  revert hk
  induction h with
  | tip => intro _; simp [states]
  | @cut l r x y cx cy ihx ihy =>
      intro hk
      have hxy : x.cost + y.cost + 1 ≤ k := hk
      have hx : x.cost ≤ k := by omega
      have hy : y.cost ≤ k := by omega
      simp only [states, Finset.mem_filter, Finset.mem_biUnion]
      refine ⟨⟨x, ihx hx, y, ihy hy, ?_⟩, hk⟩
      exact (mem_step _ _ _).mpr (Or.inl rfl)
  | @keep l r x y m cx cy hs ht ihx ihy =>
      intro hk
      have hxy : x.cost + y.cost ≤ k := hk
      have hx : x.cost ≤ k := by omega
      have hy : y.cost ≤ k := by omega
      have hx1 := certificate_nonempty cx
      have hy1 := certificate_nonempty cy
      have hm : 2 ≤ m.singles + m.blocks := by omega
      have ha : Admissible (x.singles + y.singles) (x.blocks + y.blocks) m.cherries := by
        simpa only [hs, ht] using macro_admissible m hm
      simp only [states, Finset.mem_filter, Finset.mem_biUnion]
      refine ⟨⟨x, ihx hx, y, ihy hy, ?_⟩, hk⟩
      exact (mem_step _ _ _).mpr (Or.inr ⟨m.cherries, ha, rfl⟩)

/-- Paper Theorem 3(a): soundness and completeness of the pruned dynamic program. -/
theorem states_iff (k : ℕ) (t : Shape) (q : Profile) :
    q ∈ states k t ↔ Certificate t q ∧ q.cost ≤ k := by
  constructor
  · intro h
    exact ⟨certificate_of_mem h, mem_states_cost h⟩
  · rintro ⟨h, hk⟩
    exact mem_of_certificate h k hk

theorem complete_of_closed {t : Shape} {q : Profile}
    (h : Certificate t q) (hc : Closed q) : Complete t q.fixed q.cost := by
  cases h with
  | tip => simp [Closed, leafProfile] at hc
  | @cut l r x y cx cy =>
      have hx := certificate_nonempty cx
      have hy := certificate_nonempty cy
      simp only [Closed, contract, merge] at hc
      omega
  | keep m cx cy hs ht =>
      exact Complete.fork m cx cy hs ht

theorem certificate_of_complete {l r : Shape} {c d : ℕ}
    (h : Complete (.fork l r) c d) : Certificate (.fork l r) ⟨0, 1, c, d⟩ := by
  cases h with
  | fork m cx cy hs ht => exact Certificate.keep m cx cy hs ht

/-- Paper Theorem 3(b): exactly every attainable complete cherry count at the
given contraction budget. In particular, the root is never charged. -/
theorem possible_iff (k : ℕ) (t : Shape) (c : ℕ) :
    c ∈ possible k t ↔ ∃ d, d ≤ k ∧ Complete t c d := by
  cases t with
  | tip =>
      simp only [possible, Finset.mem_singleton]
      constructor
      · intro h
        subst c
        exact ⟨0, Nat.zero_le k, Complete.tip⟩
      · rintro ⟨d, hd, h⟩
        cases h
        rfl
  | fork l r =>
      simp only [possible, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨q, ⟨hq, hc⟩, hcount⟩
        have hcert := certificate_of_mem hq
        have hcomplete := complete_of_closed hcert hc
        exact ⟨q.cost, mem_states_cost hq, hcount ▸ hcomplete⟩
      · rintro ⟨d, hd, h⟩
        refine ⟨⟨0, 1, c, d⟩, ⟨?_, ⟨rfl, rfl⟩⟩, rfl⟩
        exact (states_iff _ _ _).mpr ⟨certificate_of_complete h, hd⟩

/-- Paper Theorem 4: radius-bounded frontier coordinates and leaf-bounded counts.
These bounds make the finite-state recurrence polynomial. -/
theorem state_bounds {k : ℕ} {t : Shape} {q : Profile} (h : q ∈ states k t) :
    q.cost ≤ k ∧ 1 ≤ q.singles + q.blocks ∧
      q.singles + q.blocks ≤ q.cost + 1 ∧ q.singles + q.blocks ≤ k + 1 ∧
      2 * q.fixed + q.singles ≤ t.leaves := by
  have hc := certificate_of_mem h
  have hk := mem_states_cost h
  have hf := certificate_frontier_bound hc
  exact ⟨hk, certificate_nonempty hc, hf, by omega, certificate_leaf_bound hc⟩

end CherryUncertainty
