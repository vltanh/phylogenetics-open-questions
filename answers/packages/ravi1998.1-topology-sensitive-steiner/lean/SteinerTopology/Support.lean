import SteinerTopology.Defs

namespace SteinerTopology.Tree

universe u v
variable {L : Type u} {X : Type v} [DecidableEq L]
variable (ℓ : L → X) (M : Finset L → X)

theorem child_leaves_subset (x : X) (n : ℕ) (kids : Fin (n + 2) → Tree L X)
    (i : Fin (n + 2)) : leaves (kids i) ⊆ leaves (.node x n kids) := by
  intro j hj
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩

theorem sample_rep_mem (t : Tree L X) (z : Sample t)
    (hz : Law.Mem z (sample ℓ M t)) : z.1 ∈ leaves t := by
  induction t with
  | leaf i =>
    have he : z = (i, PUnit.unit) := hz
    subst z
    simp [leaves]
  | node x n kids ih =>
    simp only [sample, Law.mem_bind, Law.mem_uniform] at hz
    rcases hz with ⟨ys, hys, i, rfl⟩
    exact child_leaves_subset x n kids i
      (ih i (ys i) (Law.mem_pi _ ys hys i))

theorem representative_injective {n : ℕ} {kids : Fin (n + 2) → Tree L X}
    (hdis : ∀ i j, i ≠ j → Disjoint (leaves (kids i)) (leaves (kids j)))
    (z : (i : Fin (n + 2)) → Sample (kids i))
    (hz : ∀ i, (z i).1 ∈ leaves (kids i)) : Function.Injective (fun i => (z i).1) := by
  intro i j hij
  by_contra hne
  have hd := Finset.disjoint_left.mp (hdis i j hne)
  have hj : (z i).1 ∈ leaves (kids j) := by simpa only [hij] using hz j
  exact hd (hz i) hj

theorem representativeSet_nonempty {n : ℕ} {kids : Fin (n + 2) → Tree L X}
    (z : (i : Fin (n + 2)) → Sample (kids i)) : (representativeSet z).Nonempty := by
  exact ⟨(z 0).1, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

theorem representativeSet_card {n : ℕ} {kids : Fin (n + 2) → Tree L X}
    (z : (i : Fin (n + 2)) → Sample (kids i))
    (hinj : Function.Injective (fun i => (z i).1)) :
    (representativeSet z).card = n + 2 := by
  rw [representativeSet, Finset.card_image_of_injective _ hinj]
  simp

theorem representativeSet_subset (x : X) {n : ℕ}
    {kids : Fin (n + 2) → Tree L X}
    (z : (i : Fin (n + 2)) → Sample (kids i))
    (hz : ∀ i, (z i).1 ∈ leaves (kids i)) :
    representativeSet z ⊆ leaves (.node x n kids) := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  exact child_leaves_subset x n kids i (hz i)

theorem candidate_mono {U V : Finset L} (p : ℕ) (hUV : U ⊆ V) {y : X}
    (hy : Candidate U p ℓ M y) : Candidate V p ℓ M y := by
  rcases hy with ⟨i, hi, he⟩ | ⟨S, hS, hn, hc, he⟩
  · exact Or.inl ⟨i, hUV hi, he⟩
  · exact Or.inr ⟨S, hS.trans hUV, hn, hc, he⟩

theorem admissible_mono {C D : X → Prop} (hCD : ∀ x, C x → D x)
    (t : Tree L X) (A : Labeling t) (hA : Admissible C ℓ t A) :
    Admissible D ℓ t A := by
  induction t with
  | leaf i => exact hCD _ hA
  | node x n kids ih => exact ⟨hCD _ hA.1, fun i => ih i (A.2 i) (hA.2 i)⟩

/-- Every outcome is a literal candidate labeling of the input tree. -/
theorem sample_admissible (p : ℕ) (t : Tree L X) (hu : Unique t)
    (hp : DegreeBound p t) (z : Sample t) (hz : Law.Mem z (sample ℓ M t)) :
    Admissible (Candidate (leaves t) p ℓ M) ℓ t z.2 := by
  induction t with
  | leaf i =>
    exact Or.inl ⟨i, by simp [leaves], rfl⟩
  | node x n kids ih =>
    simp only [sample, Law.mem_bind, Law.mem_uniform] at hz
    rcases hz with ⟨ys, hys, i, rfl⟩
    have hs : ∀ j, Law.Mem (ys j) (sample ℓ M (kids j)) := Law.mem_pi _ ys hys
    have hm : ∀ j, (ys j).1 ∈ leaves (kids j) :=
      fun j => sample_rep_mem ℓ M (kids j) (ys j) (hs j)
    have hinj := representative_injective hu.2 ys hm
    refine ⟨Or.inr ⟨representativeSet ys, representativeSet_subset x ys hm,
      representativeSet_nonempty ys, ?_, rfl⟩, ?_⟩
    · rw [representativeSet_card ys hinj]
      exact hp.1
    · intro j
      exact admissible_mono ℓ
        (fun _ hy => candidate_mono ℓ M p (child_leaves_subset x n kids j) hy)
        (kids j) (ys j).2 (ih j (hu.1 j) (hp.2 j) (ys j) (hs j))

variable [PseudoMetricSpace X]

theorem cost_nonneg (t : Tree L X) (A : Labeling t) : 0 ≤ cost ℓ t A := by
  induction t with
  | leaf i => exact le_rfl
  | node x n kids ih =>
    exact Finset.sum_nonneg (fun i _ => add_nonneg (ih i (A.2 i)) dist_nonneg)

@[simp] theorem reference_root (t : Tree L X) :
    rootLabel ℓ t (referenceLabeling t) = rootReference ℓ t := by
  cases t <;> rfl

@[simp] theorem referenceCost_leaf (i : L) : referenceCost ℓ (.leaf i : Tree L X) = 0 := rfl

@[simp] theorem referenceCost_node (x : X) (n : ℕ) (kids : Fin (n + 2) → Tree L X) :
    referenceCost ℓ (.node x n kids) =
      ∑ i, (referenceCost ℓ (kids i) + dist x (rootReference ℓ (kids i))) := by
  simp [referenceCost, cost, referenceLabeling]

/-- The infimum formulation of the exact candidate algorithm is no larger
than any concrete admissible labeling, including the constructed witness. -/
theorem algorithmCost_le (p : ℕ) (t : Tree L X) (A : Labeling t)
    (hA : Admissible (Candidate (leaves t) p ℓ M) ℓ t A) :
    algorithmCost p ℓ M t ≤ cost ℓ t A := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨B, _, rfl⟩
    exact cost_nonneg ℓ t B
  · exact ⟨A, hA, rfl⟩

end SteinerTopology.Tree
