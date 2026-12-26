module
public import CompletionCosts.Choose
public import CompletionCosts.Graft
public import CompletionCosts.Lineage

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

theorem insertOptimal {α : Type*} [DecidableEq α] (S g : Tree α) (x : α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (sub : labels g ⊆ labels S) (hx : x ∈ labels S) (fresh : x ∉ labels g) :
    ∃ H : Tree α, (leafList H).Nodup ∧ labels H = insert x (labels g) ∧
      restrictClusters H (labels g) = clusters g ∧ ∀ C ∈ clusters S,
        lineageCount H (C ∩ labels H) ≤ max 1 (lineageCount g (C ∩ labels g)) := by
  classical
  obtain ⟨A, ha, chosen⟩ := insertionChoice S g x species sub hx
  obtain ⟨H, nd, labs, res, lift⟩ := graft g x A fresh ha gene
  refine ⟨H, nd, labs, res, ?_⟩
  intro C hc
  by_cases obs : (C ∩ labels g).Nonempty
  · let D := (clusters g).filter (fun B => B ⊆ C ∩ labels g ∧
      ∀ E ∈ clusters g, B ⊆ E → E ⊆ C ∩ labels g → E = B)
    let expand := fun B : Finset α => if x ∈ C ∧ A ⊆ B then insert x B else B
    have lifts (B : Finset α) (hb : B ∈ D) :
        expand B ∈ clusters H ∧ expand B ⊆ C ∩ labels H := by
      obtain ⟨cl, inc, _⟩ := mem_filter.mp hb
      have bc := inc.trans inter_subset_left
      have bl : B ⊆ labels H := by rw [labs]; exact (label_subset cl).trans (subset_insert _ _)
      dsimp only [expand]
      split
      next h =>
        exact ⟨(lift B cl).2 h.2, insert_subset (mem_inter.mpr ⟨h.1, by simp [labs]⟩)
          (subset_inter bc bl)⟩
      next h =>
        refine ⟨(lift B cl).1 (fun lt => ?_), subset_inter bc bl⟩
        exact (chosen C hc).2 (fun xc => h ⟨xc, lt.1⟩) B cl bc lt
    have covers (y : α) (hy : y ∈ C ∩ labels H) : ∃ B ∈ D.image expand, y ∈ B := by
      obtain ⟨yc, yh⟩ := mem_inter.mp hy
      rw [labs, mem_insert] at yh
      rcases yh with rfl | yg
      · obtain ⟨B, cl, ab, inc, hi⟩ := upperClade ha
          (subset_inter ((chosen C hc).1 yc obs) (label_subset ha))
        exact ⟨expand B, mem_image_of_mem _ (show B ∈ D from mem_filter.mpr ⟨cl, inc, hi⟩),
          by simp [expand, yc, ab]⟩
      · obtain ⟨B, cl, yb, inc, hi⟩ := upperClade (singleton_clade yg)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨yc, yg⟩))
        refine ⟨expand B, mem_image_of_mem _ (show B ∈ D from mem_filter.mpr ⟨cl, inc, hi⟩), ?_⟩
        have mem := singleton_subset_iff.mp yb
        dsimp only [expand]
        split
        · exact mem_insert_of_mem mem
        · exact mem
    have upper := coverBound H (C ∩ labels H) (D.image expand) nd inter_subset_right
      (by
        intro B hb
        obtain ⟨E, he, rfl⟩ := mem_image.mp hb
        exact lifts E he) covers
    exact le_trans (upper.trans card_image_le) (le_max_right _ _)
  · have inside : ∀ y ∈ C ∩ labels H, y = x := by
      intro y hy
      obtain ⟨yc, yh⟩ := mem_inter.mp hy
      rw [labs, mem_insert] at yh
      exact yh.resolve_right (fun yg => obs ⟨y, mem_inter.mpr ⟨yc, yg⟩⟩)
    by_cases xc : x ∈ C
    · have xh : x ∈ labels H := by simp [labs]
      have eq : C ∩ labels H = {x} := by
        exact Subset.antisymm (fun y hy => mem_singleton.mpr (inside y hy))
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨xc, xh⟩))
      rw [eq, (lineageOne H {x} nd (singleton_subset_iff.mpr xh)).mpr (singleton_clade xh)]
      exact le_max_left _ _
    · have upper := coverBound H (C ∩ labels H) ∅ nd inter_subset_right (by simp)
        (by
          intro y hy
          exact False.elim (xc (inside y hy ▸ (mem_inter.mp hy).1)))
      exact le_trans upper (Nat.zero_le _)

end CompletionCosts
