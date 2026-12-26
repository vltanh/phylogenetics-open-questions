module

public import TripletStar.Main

@[expose] public section
namespace TripletStar
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem subset_refl (A : Mask) : subset A A = true := by
  simp [subset]

private theorem subset_trans (A B C : Mask)
    (h : subset A B = true) (g : subset B C = true) : subset A C = true := by
  simp only [subset, beq_iff_eq] at *
  calc
    A.val &&& C.val = (A.val &&& B.val) &&& C.val :=
      congrArg (fun x => x &&& C.val) h.symm
    _ = A.val := by rw [Nat.and_assoc, g, h]

private theorem subset_union_left (A B : Mask) : subset A (union A B) = true := by
  have h : ∀ A B : Mask, subset A (union A B) = true := by decide +kernel
  exact h A B

private theorem subset_union_right (A B : Mask) : subset B (union A B) = true := by
  have h : ∀ A B : Mask, subset B (union A B) = true := by decide +kernel
  exact h A B

private theorem disjoint_symm (A B : Mask) (h : disjoint A B = true) : disjoint B A = true := by
  simpa only [disjoint, Nat.and_comm] using h

private theorem disjoint_of_subset (A B C : Mask)
    (h : subset A B = true) (g : disjoint B C = true) : disjoint A C = true := by
  simp only [subset, disjoint, beq_iff_eq] at *
  calc
    A.val &&& C.val = (A.val &&& B.val) &&& C.val :=
      congrArg (fun x => x &&& C.val) h.symm
    _ = 0 := by rw [Nat.and_assoc, g, Nat.and_zero]

private theorem clade_subset (t : Tree) (A : Mask) (h : HasClade t A) :
    subset A (leaves t) = true := by
  induction t with
  | empty =>
    change A = 0 at h
    subst A
    exact subset_refl 0
  | leaf a =>
    change A = singleton a at h
    rw [h]
    exact subset_refl _
  | fork l r il ir =>
    rcases h with h | h | h
    · rw [h]; exact subset_refl _
    · exact subset_trans _ _ _ (il h) (subset_union_left _ _)
    · exact subset_trans _ _ _ (ir h) (subset_union_right _ _)

theorem clades_laminar (t : Tree) (ht : Valid t) (A B : Mask)
    (ha : HasClade t A) (hb : HasClade t B) : Laminar A B := by
  induction t with
  | empty =>
    have ea : A = 0 := ha
    have eb : B = 0 := hb
    subst A; subst B
    exact Or.inl (subset_refl _)
  | leaf a =>
    have ea : A = singleton a := ha
    have eb : B = singleton a := hb
    rw [ea, eb]
    exact Or.inl (subset_refl _)
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    rcases ha with ha | ha | ha
    · exact Or.inr (Or.inl (by rw [ha]; exact clade_subset _ B hb))
    · rcases hb with hb | hb | hb
      · exact Or.inl (by rw [hb]; exact clade_subset _ A (Or.inr (Or.inl ha)))
      · exact il hl ha hb
      · apply Or.inr; apply Or.inr
        have had := disjoint_of_subset _ _ _ (clade_subset _ A ha) hd
        exact disjoint_symm _ _ (disjoint_of_subset _ _ _ (clade_subset _ B hb)
          (disjoint_symm _ _ had))
    · rcases hb with hb | hb | hb
      · exact Or.inl (by rw [hb]; exact clade_subset _ A (Or.inr (Or.inr ha)))
      · apply Or.inr; apply Or.inr
        have had := disjoint_of_subset _ _ _ (clade_subset _ A ha) (disjoint_symm _ _ hd)
        exact disjoint_symm _ _ (disjoint_of_subset _ _ _ (clade_subset _ B hb)
          (disjoint_symm _ _ had))
      · exact ir hr ha hb

private theorem maximal_chain (A : Mask) (h : Nontrivial A)
    (hc : ∀ F ∈ forcedClades, Laminar A F) : A ∈ forcedClades := by
  have all : ∀ A : Mask, Nontrivial A →
      (∀ F ∈ forcedClades, Laminar A F) → A ∈ forcedClades := by decide +kernel
  exact all A h hc

theorem witness_clades (A : Mask) (h : Nontrivial A) :
    HasClade witness A ↔ A ∈ forcedClades := by
  have all : ∀ A : Mask, Nontrivial A → (HasClade witness A ↔ A ∈ forcedClades) := by
    decide +kernel
  exact all A h

/-- Every optimum has exactly the witness's nontrivial clusters. -/
theorem optimizer_unique_topology (t : Tree) (ht : Valid t)
    (hfull : leaves t = 63) (hs : fitScore t = 40) : SameTopology t witness := by
  intro A hA
  rw [witness_clades A hA]
  constructor
  · intro ha
    apply maximal_chain A hA
    intro F hF
    exact clades_laminar t ht A F ha (optimizer_forced_clades t ht hfull hs F hF)
  · exact optimizer_forced_clades t ht hfull hs A

/-- Each proper contraction of the unique binary optimum has strictly smaller score. -/
theorem proper_contractions_lose :
    contractionScore 15 = 40 ∧ ∀ k : Contraction, k ≠ 15 → contractionScore k ≤ 38 := by
  decide +kernel

/-- Explicit supported triples whose only separating witness cluster is the named edge. -/
theorem distinguishing_triples :
    support (0, 5, 4) = 2 ∧ support (0, 4, 3) = 3 ∧
    support (3, 4, 2) = 2 ∧ support (2, 3, 1) = 2 ∧
    (∀ A : Mask, HasClade witness A → Separates A (0, 5, 4) → A = 33) ∧
    (∀ A : Mask, HasClade witness A → Separates A (0, 4, 3) → A = 49) ∧
    (∀ A : Mask, HasClade witness A → Separates A (3, 4, 2) → A = 57) ∧
    (∀ A : Mask, HasClade witness A → Separates A (2, 3, 1) → A = 61) := by
  decide +kernel

end TripletStar
