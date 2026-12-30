module

public import TomCompletion.Metric

@[expose] public section
namespace TomCompletion
variable {V : Type*} [SemilatticeInf V] {X : Set V}

theorem inf_lt_of_not_le {v w : V} (h : ¬ v ≤ w) : v ⊓ w < v := by
  apply lt_of_le_of_ne inf_le_left
  intro heq
  exact h (heq ▸ inf_le_right)

theorem ancestorCandidate_correct (hb : BreadthTwo (V := V))
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) (p q : Candidate X) :
    ancestorCandidate G η p q ↔ pairVertex p ≤ pairVertex q := by
  have hδ : 0 < δ := by linarith
  have hm := rankGap_mono hδ.le hg
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp (ancestralSlack_close hb hm hG p q)
  constructor
  · intro h
    change ancestralSlack G p q ≤ 4 * η at h
    by_contra hnot
    have hh := hg (pairVertex p ⊓ pairVertex q) (pairVertex p) (inf_lt_of_not_le hnot)
    linarith
  · intro h
    rw [inf_eq_left.mpr h] at hc₂
    change ancestralSlack G p q ≤ 4 * η
    linarith

theorem sameCandidate_correct (hb : BreadthTwo (V := V))
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) (p q : Candidate X) :
    sameCandidate G η p q ↔ pairVertex p = pairVertex q := by
  have hδ : 0 < δ := by linarith
  have hm := rankGap_mono hδ.le hg
  have hp := abs_le.mp (hG p.1 p.2)
  have hq := abs_le.mp (hG q.1 q.2)
  change -η ≤ G p.1 p.2 - H (pairVertex p) ∧
    G p.1 p.2 - H (pairVertex p) ≤ η at hp
  change -η ≤ G q.1 q.2 - H (pairVertex q) ∧
    G q.1 q.2 - H (pairVertex q) ≤ η at hq
  have hd := abs_le.mp (completedDistance_close hb hm hG p q)
  constructor
  · rintro ⟨hheight, hdist⟩
    obtain ⟨hh₁, hh₂⟩ := abs_le.mp hheight
    by_contra hne
    by_cases hpq : pairVertex p ≤ pairVertex q
    · have h := hg _ _ (lt_of_le_of_ne hpq hne)
      linarith [hp.1, hp.2, hq.1, hq.2]
    · by_cases hqp : pairVertex q ≤ pairVertex p
      · have h := hg _ _ (lt_of_le_of_ne hqp (fun h => hne h.symm))
        linarith [hp.1, hp.2, hq.1, hq.2]
      · have h₁ := hg _ _ (inf_lt_of_not_le hpq)
        have h₂ := hg _ _ (inf_lt_of_not_le hqp)
        rw [inf_comm (pairVertex q) (pairVertex p)] at h₂
        dsimp [distance] at hd
        linarith [hd.1]
  · intro heq
    have hh := congrArg H heq
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · linarith [hp.1, hp.2, hq.1, hq.2]
    · linarith [hp.1, hp.2, hq.1, hq.2]
    · have hz : distance H (pairVertex p) (pairVertex q) = 0 := by
        rw [heq]
        simp [distance]
        ring
      rw [hz] at hd
      linarith [hd.2]

theorem arcCandidate_correct [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) (p q : Candidate X) :
    arcCandidate G η p q ↔ pairVertex p ⋖ pairVertex q := by
  simp only [arcCandidate, ancestorCandidate_correct hb hη hsep hg hG,
    sameCandidate_correct hb hη hsep hg hG]
  constructor
  · rintro ⟨hpq, hne, hbetween⟩
    apply covBy_of_eq_or_eq (lt_of_le_of_ne hpq hne)
    intro v hpv hvq
    obtain ⟨s, hs⟩ := pair_coverage hb hX v
    have h := hbetween s (by simpa [hs] using hpv) (by simpa [hs] using hvq)
    simpa [hs] using h
  · intro h
    exact ⟨h.le, h.ne, fun s hs hs' => h.eq_or_eq hs hs'⟩

/-- All vertices and all arcs are recovered, uniformly in the number of observations. -/
theorem kernel_reconstruction [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {H : V → ℝ} {G : X → X → ℝ} {δ η : ℝ}
    (hη : 0 ≤ η) (hsep : 4 * η < δ) (hg : RankGap H δ)
    (hG : KernelClose G H η) :
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G η p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G η p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G η p q ↔ pairVertex p ⋖ pairVertex q) := by
  exact ⟨pair_coverage hb hX, sameCandidate_correct hb hη hsep hg hG,
    ancestorCandidate_correct hb hη hsep hg hG,
    arcCandidate_correct hb hX hη hsep hg hG⟩

theorem data_reconstruction [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {H : V → ℝ} (h0 : H ⊥ = 0) {D : X → X → ℝ} {δ ε : ℝ}
    (hε : 0 ≤ ε) (hsep : 6 * ε < δ) (hg : RankGap H δ)
    (hD : DataClose D H ε) :
    let G := overlap D (⟨⊥, hX.1⟩ : X)
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p q, sameCandidate G (3 * ε / 2) p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, ancestorCandidate G (3 * ε / 2) p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, arcCandidate G (3 * ε / 2) p q ↔ pairVertex p ⋖ pairVertex q) := by
  apply kernel_reconstruction hb hX (by linarith) (by linarith) hg
  exact overlap_close h0 hD ⟨⊥, hX.1⟩ rfl

end TomCompletion
