module

public import TerminalGapTilt.Tilt

@[expose] public section

open scoped BigOperators

namespace TerminalGapTilt

private theorem oriented_consistency {V : Type} (T : RootedTree V) (lengths : V → ℕ)
    (A : V → V → Word) :
    consistent T lengths (orientWords T A) ↔
      ∀ v p, T.parent v = some p → endpoints (A p v) = (lengths p, lengths v) := by
  constructor
  · intro h v p hp
    simpa [orientWords, hp] using h.2 v p hp
  · intro h
    refine ⟨by simp [orientWords, T.rootHasNoParent], ?_⟩
    intro v p hp
    simpa [orientWords, hp] using h v p hp

private theorem consistency_of_root_move {V : Type} (T U : RootedTree V)
    (lengths : V → ℕ) (A : V → V → Word)
    (forward : T.parent U.root = some T.root) (back : U.parent T.root = some U.root)
    (others : ∀ v, v ≠ T.root → v ≠ U.root → T.parent v = U.parent v)
    (tr : ∀ v w, (A v w).map Move.transpose = A w v)
    (h : consistent T lengths (orientWords T A)) :
    consistent U lengths (orientWords U A) := by
  apply (oriented_consistency U lengths A).2
  have hc := (oriented_consistency T lengths A).1 h
  intro v p hp
  by_cases ht : v = T.root
  · subst v
    have he := Option.some.inj (back.symm.trans hp)
    subst p
    rw [← tr T.root U.root, endpoints_transpose, hc _ _ forward]
    rfl
  · have hu : v ≠ U.root := by
      intro hv
      subst v
      rw [U.rootHasNoParent] at hp
      cases hp
    exact hc v p ((others v ht hu).trans hp)

/-- Moving the root across an edge leaves the compatible edge law unchanged. -/
theorem rooted_mass_adjacent_move {V S : Type} [Fintype V] [Fintype S]
    (T U : RootedTree V) (H : HMM S) (eta : ℝ) (lengths : V → ℕ) (A : V → V → Word)
    (forward : T.parent U.root = some T.root) (back : U.parent T.root = some U.root)
    (others : ∀ v, v ≠ T.root → v ≠ U.root → T.parent v = U.parent v)
    (tr : ∀ v w, (A v w).map Move.transpose = A w v) (sym : symmetric H) :
    rootedMass T H eta lengths (orientWords T A) =
      rootedMass U H eta lengths (orientWords U A) := by
  classical
  have hne : T.root ≠ U.root := by
    intro h
    rw [← h, T.rootHasNoParent] at forward
    cases forward
  have hcons : consistent T lengths (orientWords T A) ↔
      consistent U lengths (orientWords U A) :=
    ⟨consistency_of_root_move T U lengths A forward back others tr,
      consistency_of_root_move U T lengths A back forward (fun v hU hT => (others v hT hU).symm) tr⟩
  by_cases hb : consistent T lengths (orientWords T A) ∧
      (∀ v, 0 < endpointMarginal H eta (lengths v))
  · have hp := hb.2
    let edge (R : RootedTree V) (v : V) : ℝ :=
      match R.parent v with
      | none => 1
      | some p => normalizedWord H eta (A p v) / endpointMarginal H eta (lengths p)
    have hformula (R : RootedTree V) (hc : consistent R lengths (orientWords R A)) :
        rootedMass R H eta lengths (orientWords R A) =
          endpointMarginal H eta (lengths R.root) * ∏ v, edge R v := by
      unfold rootedMass
      rw [ite_eq_left ⟨hc, hp⟩]
      congr 1
      apply Finset.prod_congr rfl
      intro v _
      cases hparent : R.parent v <;> simp [orientWords, edge, hparent]
    rw [hformula T hb.1, hformula U (hcons.1 hb.1)]
    let rest := ((Finset.univ : Finset V).erase T.root).erase U.root
    have hsplit (f : V → ℝ) : (∏ v, f v) = (∏ v ∈ rest, f v) * f U.root * f T.root := by
      exact ((congrArg (· * f T.root) (Finset.prod_erase_mul _ f
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩))).trans
        (Finset.prod_erase_mul _ f (Finset.mem_univ _))).symm
    have hrest : (∏ v ∈ rest, edge T v) = ∏ v ∈ rest, edge U v := by
      apply Finset.prod_congr rfl
      intro v hv
      have hu := (Finset.mem_erase.mp hv).1
      have ht := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp only [edge, others v ht hu]
    rw [hsplit (edge T), hsplit (edge U), hrest]
    simp only [edge, T.rootHasNoParent, U.rootHasNoParent, forward, back, mul_one]
    rw [← tr T.root U.root, normalized_word_transpose H eta sym]
    field_simp [(hp T.root).ne', (hp U.root).ne']
  · have hno : ¬ (consistent U lengths (orientWords U A) ∧
        (∀ v, 0 < endpointMarginal H eta (lengths v))) :=
      fun h => hb ⟨hcons.2 h.1, h.2⟩
    unfold rootedMass
    rw [ite_eq_right hb, ite_eq_right hno]

end TerminalGapTilt
