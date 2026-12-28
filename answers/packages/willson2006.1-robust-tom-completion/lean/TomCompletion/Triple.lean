module

public import TomCompletion.TripleDefs
public import TomCompletion.Main

@[expose] public section
namespace TomCompletion

noncomputable section

variable {V : Type*} [SemilatticeInf V] {X : Set V}

theorem shared_error [OrderBot V] {H : V → ℝ} (h0 : H ⊥ = 0)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D H ε)
    (root : X) (hr : root.val = ⊥) (a b x c : X) (hx : x = a ∨ x = b) :
    |overlap D root a b - overlap D root x c -
      (H (a.val ⊓ b.val) - H (x.val ⊓ c.val))| ≤ 2 * ε := by
  have h₁ := overlap_exact H h0 root a b hr
  have h₂ := overlap_exact H h0 root x c hr
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp (hD root c)
  obtain ⟨hab₁, hab₂⟩ := abs_le.mp (hD a b)
  obtain ⟨hxc₁, hxc₂⟩ := abs_le.mp (hD x c)
  dsimp [overlap] at h₁ h₂ ⊢
  rcases hx with rfl | rfl
  · obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hD root b)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨ha₁, ha₂⟩ := abs_le.mp (hD root a)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem label_test [OrderBot V] (hb : BreadthTwo (V := V))
    {H : V → ℝ} (h0 : H ⊥ = 0) {D : X → X → ℝ} {δ ε : ℝ}
    (hε : 0 ≤ ε) (hsep : 4 * ε < δ) (hg : RankGap H δ)
    (hD : DataClose D H ε) (root : X) (hr : root.val = ⊥)
    (p : Candidate X) (c : X) :
    belowLabel (overlap D root) ε p c ↔ pairVertex p ≤ c.val := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (shared_error h0 hD root hr a b a c (.inl rfl))
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (shared_error h0 hD root hr a b b c (.inr rfl))
  dsimp [pairVertex, belowLabel]
  constructor
  · rintro ⟨ha, hb'⟩
    by_contra h
    have hlt := inf_lt_of_not_le h
    have gap := hg _ _ hlt
    rcases hb a.val b.val c.val with he | he | he
    · exact hlt.ne he
    · rw [he] at gap
      linarith
    · rw [he] at gap
      linarith
  · intro h
    have hm := rankGap_mono (by linarith : 0 ≤ δ) hg
    have h₁ := hm (le_inf inf_le_left h)
    have h₂ := hm (le_inf inf_le_right h)
    constructor <;> linarith

theorem pair_tests [OrderBot V] (hb : BreadthTwo (V := V))
    {H : V → ℝ} (h0 : H ⊥ = 0) {D : X → X → ℝ} {δ ε : ℝ}
    (hε : 0 ≤ ε) (hsep : 4 * ε < δ) (hg : RankGap H δ)
    (hD : DataClose D H ε) (root : X) (hr : root.val = ⊥)
    (p q : Candidate X) :
    (belowPair (overlap D root) ε p q ↔ pairVertex p ≤ pairVertex q) ∧
    (samePair (overlap D root) ε p q ↔ pairVertex p = pairVertex q) := by
  simp only [belowPair, samePair, label_test hb h0 hε hsep hg hD root hr]
  refine ⟨le_inf_iff.symm, ?_⟩
  constructor
  · intro h
    exact le_antisymm
      (le_inf ((h q.1).mpr inf_le_left) ((h q.2).mpr inf_le_right))
      (le_inf ((h p.1).mp inf_le_left) ((h p.2).mp inf_le_right))
  · intro h c
    rw [h]

theorem tom_sharp_reconstruction [Fintype V] [OrderBot V]
    (hb : BreadthTwo (V := V)) (hX : Base X)
    {h : V → ℝ} (hT : TomOrigins h) {D : X → X → ℝ} {δ ε : ℝ}
    (hδ : PositiveGap h δ) (hε : 0 ≤ ε) (hsep : 4 * ε < δ)
    (hD : ∀ a b, |D a b - originDistance h a.val b.val| ≤ ε) :
    let G := overlap D (⟨⊥, hX.1⟩ : X)
    Function.Surjective (pairVertex (X := X)) ∧
    (∀ p c, belowLabel G ε p c ↔ pairVertex p ≤ c.val) ∧
    (∀ p q, samePair G ε p q ↔ pairVertex p = pairVertex q) ∧
    (∀ p q, belowPair G ε p q ↔ pairVertex p ≤ pairVertex q) ∧
    (∀ p q, edgePair G ε p q ↔ pairVertex p ⋖ pairVertex q) := by
  have hc : DataClose D (depth h) ε := by
    intro a b
    simpa only [originDistance_eq] using hD a b
  have hl := label_test hb (depth_bot h hT.1) hε hsep (depth_rankGap hT hδ) hc
    ⟨⊥, hX.1⟩ rfl
  have ht := pair_tests hb (depth_bot h hT.1) hε hsep (depth_rankGap hT hδ) hc
    ⟨⊥, hX.1⟩ rfl
  have ident := fun p q => (ht p q).2
  have below := fun p q => (ht p q).1
  refine ⟨pair_coverage hb hX, hl, ident, below, ?_⟩
  intro p q
  simp only [edgePair, below, ident]
  constructor
  · rintro ⟨hpq, hne, hbetween⟩
    apply covBy_of_eq_or_eq (lt_of_le_of_ne hpq hne)
    intro v hpv hvq
    obtain ⟨s, hs⟩ := pair_coverage hb hX v
    subst v
    exact hbetween s hpv hvq
  · intro h
    exact ⟨h.le, h.ne, fun s hs hs' => h.eq_or_eq hs hs'⟩

end

end TomCompletion
