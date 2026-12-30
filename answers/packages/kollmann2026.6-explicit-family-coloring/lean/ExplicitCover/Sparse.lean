module

public import ExplicitCover.Color

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {α : Type} {F : Finset α}

lemma sparse_rule (req : α → List (Position × Bool)) (choose : Position → Bool → α)
    (h : ∀ p s, (∃ a ∈ F, (p,s) ∈ req a) →
      choose p s ∈ F ∧ (p,s) ∈ req (choose p s)) :
    Coloring F (fun a b => ∃ p s, (p,s) ∈ req a ∧ (p,!s) ∈ req b ∧
      (a = choose p s ∨ b = choose p (!s))) 2 ↔
    Coloring F (fun a b => Opposed (req a) (req b)) 2 := by
  constructor
  · rintro ⟨c,b,g⟩
    refine ⟨c,b,?_⟩
    rintro a ha u hu ⟨p,s,A,U⟩
    obtain ⟨j,J⟩ := h p s ⟨a,ha,A⟩
    obtain ⟨l,L⟩ := h p (!s) ⟨u,hu,U⟩
    have e := g _ ha _ l ⟨p,s,A,L,.inr rfl⟩
    have f := g _ j _ l ⟨p,s,J,L,.inl rfl⟩
    have w := g _ j _ hu ⟨p,s,J,U,.inl rfl⟩
    have := b _ j
    have := b _ l
    have := b _ ha
    omega
  rintro ⟨c,b,g⟩
  refine ⟨c,b,?_⟩
  rintro a ha u hu ⟨p,s,A,U,_⟩
  exact g _ ha _ hu ⟨p,s,A,U⟩

/-- `thm:two` A sparse bipartiteness test for the two-sequence budget. -/
theorem Proof.sparse_cover (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A)
    (choose : Position → Bool → Finset ℕ)
    (hchoose : ∀ p s, (Bucket T F p s).Nonempty → choose p s ∈ Bucket T F p s) :
    Coverable T F 2 ↔ Coloring F (SparseConflict T choose) 2 := by
  rw [Proof.coverable_iff_colorable T ht F hf 2]
  symm
  apply sparse_rule (F := F) (fun a => T.profile a false) choose
  rintro p s ⟨a,h,k⟩
  have m := hchoose p s ⟨a, mem_filter.mpr ⟨h,k⟩⟩
  exact mem_filter.mp m

/-- `lem:sparse` Opposite buckets need only representative edges for two colors. -/
theorem Proof.two_coloring_sparsification (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A)
    (choose : Position → Bool → Finset ℕ)
    (hchoose : ∀ p s, (Bucket T F p s).Nonempty → choose p s ∈ Bucket T F p s) :
    Coloring F (SparseConflict T choose) 2 ↔ Coloring F (Conflict T) 2 := by
  exact (Proof.sparse_cover T ht F hf choose hchoose).symm.trans
    (Proof.coverable_iff_colorable T ht F hf 2)

end ExplicitCover
