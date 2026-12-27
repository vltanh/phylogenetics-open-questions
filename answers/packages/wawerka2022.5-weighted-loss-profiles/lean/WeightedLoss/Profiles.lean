module

public import WeightedLoss.Lifting

@[expose] public section

namespace WeightedLoss

/-- Exact local recurrence, derived by eliminating the LCA constructors. -/
theorem at_branch_scores (a b : Gene) (t : Tag) (l r : Host) :
    AtScores (.fork a b) (.branch t l r) =
      convolution (AtScores a (.branch t l r)) (AtScores b (.branch t l r)) 1 0 ∪
      convolution (AtScores a (.branch t l r)) (DownScores b l) 1 1 ∪
      convolution (AtScores a (.branch t l r)) (DownScores b r) 1 1 ∪
      convolution (DownScores a l) (AtScores b (.branch t l r)) 1 1 ∪
      convolution (DownScores a r) (AtScores b (.branch t l r)) 1 1 ∪
      convolution (DownScores a l) (DownScores b r) 0 0 ∪
      convolution (DownScores a r) (DownScores b l) 0 0 := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    cases e <;>
      simp only [Set.mem_union, convolution, Set.mem_setOf_eq, At.score, AtScores, DownScores] <;>
      aesop
  · simp only [Set.mem_union, convolution, Set.mem_setOf_eq]
    intro hp
    rcases hp with ((((((hp | hp) | hp) | hp) | hp) | hp) | hp)
    · rcases hp with ⟨x, ⟨ex, rfl⟩, y, ⟨ey, rfl⟩, rfl⟩
      exact ⟨At.both ex ey, rfl⟩
    · rcases hp with ⟨x, ⟨ex, rfl⟩, y, ⟨ey, rfl⟩, rfl⟩
      exact ⟨At.oneLL ex ey, rfl⟩
    · rcases hp with ⟨x, ⟨ex, rfl⟩, y, ⟨ey, rfl⟩, rfl⟩
      exact ⟨At.oneLR ex ey, rfl⟩
    · rcases hp with ⟨x, ⟨ex, rfl⟩, y, ⟨ey, rfl⟩, rfl⟩
      exact ⟨At.oneRL ex ey, rfl⟩
    · rcases hp with ⟨x, ⟨ex, rfl⟩, y, ⟨ey, rfl⟩, rfl⟩
      exact ⟨At.oneRR ex ey, rfl⟩
    · rcases hp with ⟨x, ⟨ex, rfl⟩, y, ⟨ey, rfl⟩, rfl⟩
      exact ⟨At.split ex ey, rfl⟩
    · rcases hp with ⟨x, ⟨ex, rfl⟩, y, ⟨ey, rfl⟩, rfl⟩
      exact ⟨At.splitRev ex ey, rfl⟩

theorem down_branch_scores (g : Gene) (t : Tag) (l r : Host) :
    DownScores g (.branch t l r) = AtScores g (.branch t l r) ∪
      (shiftLoss · t.leftWeight) '' DownScores g l ∪
      (shiftLoss · t.rightWeight) '' DownScores g r := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    cases e with
    | here e => exact Or.inl (Or.inl ⟨e, rfl⟩)
    | left e => exact Or.inl (Or.inr ⟨e.score, ⟨e, rfl⟩, rfl⟩)
    | right e => exact Or.inr ⟨e.score, ⟨e, rfl⟩, rfl⟩
  · rintro ((⟨e, rfl⟩ | ⟨q, ⟨e, rfl⟩, rfl⟩) | ⟨q, ⟨e, rfl⟩, rfl⟩)
    · exact ⟨Down.here e, rfl⟩
    · exact ⟨Down.left e, rfl⟩
    · exact ⟨Down.right e, rfl⟩

theorem down_unary_scores (g : Gene) (h : Host) :
    DownScores g (.unary h) = DownScores g h := by
  ext p
  constructor
  · rintro ⟨e, he⟩
    cases e with
    | unary e => exact ⟨e, he⟩
    | here e =>
        have hn : ¬Nonempty (At g (.unary h)) := by
          intro hx
          obtain ⟨x⟩ := hx
          -- No exact-root LCA constructor can end at a unary occurrence.
          have noUnary : ∀ g : Gene, ¬Nonempty (At g (.unary h)) := by
            intro g
            induction g with
            | leaf x => rintro ⟨z⟩; cases z
            | fork a b ia ib =>
                rintro ⟨z⟩
                cases z with
                | both x y => exact ia ⟨x⟩
          exact noUnary g ⟨x⟩
        exact (hn ⟨e⟩).elim
  · rintro ⟨e, rfl⟩
    exact ⟨Down.unary e, rfl⟩

theorem profile_subset (A : Set Score) : profile A ⊆ A := fun _ h => h.1

/-- Every attainable vector has a same-duplication minimum-loss representative. -/
theorem profile_covers {A : Set Score} {p : Score} (hp : p ∈ A) :
    ∃ q ∈ profile A, SameDupLeLoss q p := by
  classical
  have hex : ∃ k : ℕ, (p.1, k) ∈ A := ⟨p.2, by simpa using hp⟩
  refine ⟨(p.1, Nat.find hex), ⟨Nat.find_spec hex, ?_⟩, rfl, ?_⟩
  · intro q hq hd
    apply Nat.find_min' hex
    change q.1 = p.1 at hd
    rw [← hd]
    exact hq
  · exact Nat.find_min' hex (by simpa using hp)

theorem profile_unique {A : Set Score} {p q : Score}
    (hp : p ∈ profile A) (hq : q ∈ profile A) (hd : p.1 = q.1) : p = q := by
  have h1 := hp.2 q hq.1 hd.symm
  have h2 := hq.2 p hp.1 hd
  exact Prod.ext hd (Nat.le_antisymm h1 h2)

theorem profile_refines (A : Set Score) : Refines A (profile A) :=
  ⟨profile_subset A, fun _ hp => profile_covers hp⟩

theorem profile_eq_of_refines {A B : Set Score} (h : Refines A B) :
    profile A = profile B := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, hd, hl⟩ := h.2 p hp.1
    have hrev := hp.2 q (h.1 hq) hd
    have hqp : q = p := Prod.ext hd (Nat.le_antisymm hl hrev)
    subst q
    exact ⟨hq, fun q hq hd => hp.2 q (h.1 hq) hd⟩
  · intro hp
    refine ⟨h.1 hp.1, ?_⟩
    intro q hq hd
    obtain ⟨r, hr, hrd, hrl⟩ := h.2 q hq
    have hpr := hp.2 r hr (hrd.trans hd)
    exact hpr.trans hrl

theorem convolution_refines {A A' B B' : Set Score}
    (ha : Refines A A') (hb : Refines B B') (d l : ℕ) :
    Refines (convolution A B d l) (convolution A' B' d l) := by
  constructor
  · rintro p ⟨a, ha', b, hb', rfl⟩
    exact ⟨a, ha.1 ha', b, hb.1 hb', rfl⟩
  · rintro p ⟨a, ha', b, hb', rfl⟩
    obtain ⟨aa, haa, hda⟩ := ha.2 a ha'
    obtain ⟨bb, hbb, hdb⟩ := hb.2 b hb'
    exact ⟨joinScore aa bb d l, ⟨aa, haa, bb, hbb, rfl⟩,
      joinScore_mono hda hdb d l⟩

theorem profile_convolution (A B : Set Score) (d l : ℕ) :
    profile (convolution A B d l) =
      profile (convolution (profile A) (profile B) d l) :=
  profile_eq_of_refines (convolution_refines (profile_refines A) (profile_refines B) d l)

theorem union_refines {A A' B B' : Set Score}
    (ha : Refines A A') (hb : Refines B B') : Refines (A ∪ B) (A' ∪ B') := by
  constructor
  · intro p hp
    rcases hp with hp | hp
    · exact Or.inl (ha.1 hp)
    · exact Or.inr (hb.1 hp)
  · intro p hp
    rcases hp with hp | hp
    · obtain ⟨q, hq, hd⟩ := ha.2 p hp
      exact ⟨q, Or.inl hq, hd⟩
    · obtain ⟨q, hq, hd⟩ := hb.2 p hp
      exact ⟨q, Or.inr hq, hd⟩

theorem profile_union (A B : Set Score) :
    profile (A ∪ B) = profile (profile A ∪ profile B) :=
  profile_eq_of_refines (union_refines (profile_refines A) (profile_refines B))

theorem weighted_profile_representative {A : Set Score} {p : Score} (hp : p ∈ A)
    (α β : ℝ) (hβ : 0 ≤ β) :
    ∃ q ∈ profile A, weightedCost α β q ≤ weightedCost α β p := by
  obtain ⟨q, hq, hd⟩ := profile_covers hp
  exact ⟨q, hq, weighted_lower_bound hd α β hβ⟩

theorem Gene.internals_add_one (g : Gene) : g.internals + 1 = g.leaves := by
  induction g with
  | leaf x => rfl
  | fork a b ia ib => simp only [Gene.internals, Gene.leaves]; omega

theorem finite_profile_card {g : Gene} {h : Host} (P : Finset Score)
    (hP : ∀ p ∈ P, p ∈ profile (AtScores g h)) : P.card ≤ g.leaves := by
  have hinj : Set.InjOn Prod.fst (↑P : Set Score) := by
    intro a ha b hb hd
    exact profile_unique (hP a ha) (hP b hb) hd
  have hcard : (P.image Prod.fst).card = P.card := Finset.card_image_iff.mpr hinj
  have hsub : P.image Prod.fst ⊆ Finset.range (g.internals + 1) := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨a, ha⟩ := (hP p hp).1
    apply Finset.mem_range.mpr
    have hb := a.dup_bound
    rw [ha] at hb
    omega
  have hb := Finset.card_le_card hsub
  simpa [hcard, Gene.internals_add_one] using hb

/-- Every pair of gene leaves is separated at one and only one gene fork. -/
theorem convolution_work_identity (g : Gene) :
    2 * g.crossWork + g.leaves = g.leaves * g.leaves := by
  induction g with
  | leaf x => simp [Gene.crossWork, Gene.leaves]
  | fork a b ia ib =>
      simp only [Gene.crossWork, Gene.leaves]
      nlinarith

theorem Gene.leaves_pos (g : Gene) : 1 ≤ g.leaves := by
  induction g with
  | leaf x => rfl
  | fork a b ia ib => simp only [Gene.leaves]; omega

theorem profile_scan_work (g : Gene) : g.scanWork ≤ g.leaves * g.leaves := by
  induction g with
  | leaf x => simp [Gene.scanWork, Gene.leaves]
  | fork a b ia ib =>
      have ha := a.leaves_pos
      have hb := b.leaves_pos
      have hc : a.leaves ≤ a.leaves * b.leaves := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left a.leaves hb
      have hd : b.leaves ≤ a.leaves * b.leaves := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right b.leaves ha
      simp only [Gene.scanWork, Gene.leaves]
      nlinarith

theorem branching_call_count (r : ℕ) : calls r + 1 = 2 ^ (r + 1) := by
  induction r with
  | zero => norm_num [calls]
  | succ r ih => simp only [calls, Nat.pow_succ] at *; omega

theorem event_loss_identity (e : Event) : e.loss = e.dc + 2 * e.dup := by
  cases e with
  | mk a b d => cases d <;> simp [Event.loss, Event.dc, Event.dup] <;> ring

theorem event_sum_loss_identity (es : List Event) :
    (es.map Event.loss).sum = (es.map Event.dc).sum + 2 * (es.map Event.dup).sum := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.sum_cons, event_loss_identity, ih]; ring

theorem event_weighted_identity (es : List Event) (α β : ℝ) :
    α * (((es.map Event.dup).sum : ℤ) : ℝ) +
      β * (((es.map Event.loss).sum : ℤ) : ℝ) =
    β * (((es.map Event.dc).sum : ℤ) : ℝ) +
      (α + 2 * β) * (((es.map Event.dup).sum : ℤ) : ℝ) := by
  rw [event_sum_loss_identity]
  push_cast
  ring

end WeightedLoss
