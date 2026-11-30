import Mathlib

/-! Finite strict-singleton obstructions. Source-reviewed draft, uncompiled.
The support-tree network bridge is a paper proof, not a Lean target here. -/
namespace SingletonObstructions

variable {Taxon : Type*} [Fintype Taxon] [DecidableEq Taxon]

def StrictThree (d : Taxon → Taxon → ℚ) (a b c : Taxon) : Prop :=
  (d a b < d a c ∧ d a c = d b c) ∨
  (d a c < d a b ∧ d a b = d b c) ∨
  (d b c < d a b ∧ d a b = d a c)

def ValidTriple (d : Taxon → Taxon → ℚ) (t : Finset Taxon) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t,
    a ≠ b → a ≠ c → b ≠ c → StrictThree d a b c

def ValidOn (d : Taxon → Taxon → ℚ) (S : Finset Taxon) : Prop :=
  ∀ t : Finset Taxon, t ⊆ S → t.card = 3 → ValidTriple d t

noncomputable def Forbidden (d : Taxon → Taxon → ℚ) : Finset (Finset Taxon) := by
  classical
  exact Finset.univ.filter (fun t => t.card = 3 ∧ ¬ ValidTriple d t)

def Hits (d : Taxon → Taxon → ℚ) (K : Finset Taxon) : Prop :=
  ∀ t ∈ Forbidden d, ¬ Disjoint t K

theorem valid_remainder_iff_hits (d : Taxon → Taxon → ℚ)
    (K : Finset Taxon) :
    ValidOn d (Finset.univ \ K) ↔ Hits d K := by
  classical
  constructor
  · intro hvalid t ht hdisj
    have hbad : t.card = 3 ∧ ¬ ValidTriple d t :=
      (Finset.mem_filter.mp ht).2
    have hsub : t ⊆ Finset.univ \ K := by
      intro x hx
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_univ _, (Finset.disjoint_left.mp hdisj) hx⟩
    exact hbad.2 (hvalid t hsub hbad.1)
  · intro hhit t hsub hcard
    by_contra hnot
    have ht : t ∈ Forbidden d := by
      unfold Forbidden
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcard, hnot⟩⟩
    have hd : Disjoint t K := Finset.disjoint_left.mpr (by
      intro x hx hxK
      exact (Finset.mem_sdiff.mp (hsub hx)).2 hxK)
    exact (hhit t ht) hd

theorem hits_iff_no_forbidden_subset (d : Taxon → Taxon → ℚ)
    (K : Finset Taxon) :
    Hits d K ↔ ∀ t ∈ Forbidden d, ¬ t ⊆ (Finset.univ \ K) := by
  classical
  constructor
  · intro hh t ht hsub
    apply hh t ht
    exact Finset.disjoint_left.mpr (fun x hxt hxK =>
      (Finset.mem_sdiff.mp (hsub hxt)).2 hxK)
  · intro hh t ht hd
    apply hh t ht
    intro x hxt
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (Finset.disjoint_left.mp hd) hxt⟩

theorem disjoint_packing_lower_bound
    (M : Finset (Finset Taxon)) (K : Finset Taxon)
    (hsep : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t)
    (hhit : ∀ s ∈ M, ∃ x, x ∈ s ∧ x ∈ K) :
    M.card ≤ K.card := by
  classical
  let f : {s : Finset Taxon // s ∈ M} → Taxon :=
    fun s => Classical.choose (hhit s.1 s.2)
  have hmem (s : {s : Finset Taxon // s ∈ M}) :
      f s ∈ s.1 ∧ f s ∈ K := Classical.choose_spec (hhit s.1 s.2)
  have hinj : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    by_contra hneq
    have hdisj := hsep s.1 s.2 t.1 t.2 hneq
    have hxt : f s ∈ t.1 := by simpa [hst] using (hmem t).1
    exact (Finset.disjoint_left.mp hdisj) (hmem s).1 hxt
  have himage : (Finset.univ.image f) ⊆ K := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hmem s).2
  calc
    M.card = Fintype.card {s : Finset Taxon // s ∈ M} := by simp
    _ = (Finset.univ.image f).card := by
      exact (Finset.card_image_of_injective _ hinj).symm
    _ ≤ K.card := Finset.card_le_card himage

end SingletonObstructions
