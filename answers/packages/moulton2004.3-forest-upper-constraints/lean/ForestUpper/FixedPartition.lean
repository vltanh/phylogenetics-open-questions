import ForestUpper.Main

namespace ForestUpper

variable {α : Type*}

/-- Two blocks of a partition sharing a point must coincide. -/
lemma block_eq_of_mem (P : Partition α) {A B : Set α}
    (hA : A ∈ P.blocks) (hB : B ∈ P.blocks) {x : α}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne
  exact P.apart A hA B hB hne x hxA hxB

lemma block_eq_of_subset (P : Partition α) {A B : Set α}
    (hA : A ∈ P.blocks) (hB : B ∈ P.blocks) (h : A ⊆ B) : A = B := by
  obtain ⟨x, hx⟩ := P.nonempty A hA
  exact block_eq_of_mem P hA hB hx (h hx)

/-- Rooting both restricted splits at the same taxon removes the complement ambiguity. -/
theorem rooted_restrictions_laminar {B C D S T : Set α} {r : α}
    (hrB : r ∈ B) (hrC : r ∉ C) (hrD : r ∉ D)
    (hS : Restricts S B C) (hT : Restricts T B D)
    (hST : S ⊆ T ∨ T ⊆ S ∨ Apart S T) :
    C ⊆ D ∨ D ⊆ C ∨ Apart C D := by
  classical
  rcases hS with hS | hS <;> rcases hT with hT | hT
  · subst C; subst D
    rcases hST with hST | hTS | hApart
    · exact Or.inl (fun x hx => ⟨hST hx.1, hx.2⟩)
    · exact Or.inr (Or.inl (fun x hx => ⟨hTS hx.1, hx.2⟩))
    · exact Or.inr (Or.inr (fun x hx hy => hApart x hx.1 hy.1))
  · subst C; subst D
    have hrS : r ∉ S := fun h => hrC ⟨h, hrB⟩
    have hrT : r ∈ T := by
      by_contra h
      exact hrD ⟨hrB, h⟩
    rcases hST with hST | hTS | hApart
    · exact Or.inr (Or.inr (fun x hx hy => hy.2 (hST hx.1)))
    · exact (hrS (hTS hrT)).elim
    · exact Or.inl (fun x hx => ⟨hx.2, fun ht => hApart x hx.1 ht⟩)
  · subst C; subst D
    have hrS : r ∈ S := by
      by_contra h
      exact hrC ⟨hrB, h⟩
    have hrT : r ∉ T := fun h => hrD ⟨h, hrB⟩
    rcases hST with hST | hTS | hApart
    · exact (hrT (hST hrS)).elim
    · exact Or.inr (Or.inr (fun x hx hy => hx.2 (hTS hy.1)))
    · exact Or.inr (Or.inl (fun x hx =>
        ⟨hx.2, fun hs => hApart x hs hx.1⟩))
  · subst C; subst D
    have hrS : r ∈ S := by
      by_contra h
      exact hrC ⟨hrB, h⟩
    have hrT : r ∈ T := by
      by_contra h
      exact hrD ⟨hrB, h⟩
    rcases hST with hST | hTS | hApart
    · exact Or.inr (Or.inl (fun x hx => ⟨hx.1, fun hs => hx.2 (hST hs)⟩))
    · exact Or.inl (fun x hx => ⟨hx.1, fun ht => hx.2 (hTS ht)⟩)
    · exact (hApart r hrS hrT).elim

lemma union_within {P : Partition α} {Fs : Set (Forest α)}
    (hpart : SamePartition P Fs) {B : Set α} (hB : B ∈ P.blocks)
    {C : Set α} (hC : C ∈ UnionClades Fs B) : C ⊆ B := by
  obtain ⟨F, hF, hCF⟩ := hC
  exact F.within B ((hpart F hF).symm ▸ hB) C hCF

/-- A common upper bound forces componentwise compatibility of the split union. -/
theorem upper_forces_union_laminar {P : Partition α} {Fs : Set (Forest α)}
    (hpart : SamePartition P Fs) (r : Set α → α)
    (hr : ∀ B ∈ P.blocks, r B ∈ B) (hroot : RootedAt Fs r)
    (hproper : ProperClades Fs) (hupper : HasUpper Fs) :
    ∀ B ∈ P.blocks, Laminar (UnionClades Fs B) := by
  obtain ⟨G, hG⟩ := hupper
  intro B hB C hC D hD
  obtain ⟨F, hF, hCF⟩ := hC
  obtain ⟨F', hF', hDF'⟩ := hD
  have hBF : B ∈ F.partition.blocks := (hpart F hF).symm ▸ hB
  have hBF' : B ∈ F'.partition.blocks := (hpart F' hF').symm ▸ hB
  have hrC : r B ∉ C := hroot F hF B hBF C hCF
  have hrD : r B ∉ D := hroot F' hF' B hBF' D hDF'
  have hactiveC : Active B C :=
    ⟨hproper F hF B hBF C hCF, ⟨r B, hr B hB, hrC⟩⟩
  have hactiveD : Active B D :=
    ⟨hproper F' hF' B hBF' D hDF', ⟨r B, hr B hB, hrD⟩⟩
  obtain ⟨A, hA, hBA, hdisplay⟩ := (hG F hF).1 B hBF
  obtain ⟨A', hA', hBA', hdisplay'⟩ := (hG F' hF').1 B hBF'
  have hAA' : A = A' :=
    block_eq_of_mem G.partition hA hA' (hBA (hr B hB)) (hBA' (hr B hB))
  subst A'
  obtain ⟨S, hS, hresC⟩ := hdisplay C hCF hactiveC
  obtain ⟨T, hT, hresD⟩ := hdisplay' D hDF' hactiveD
  exact rooted_restrictions_laminar (hr B hB) hrC hrD hresC hresD
    (G.laminar A hA S hS T hT)

/-- Every input lies below the union forest. -/
theorem below_unionForest {P : Partition α} {Fs : Set (Forest α)}
    (hpart : SamePartition P Fs)
    (hcompat : ∀ B ∈ P.blocks, Laminar (UnionClades Fs B))
    {F : Forest α} (hF : F ∈ Fs) :
    Below F (unionForest P Fs hpart hcompat) := by
  constructor
  · intro B hB
    have hBP : B ∈ P.blocks := hpart F hF ▸ hB
    refine ⟨B, hBP, fun _ hx => hx, ?_⟩
    intro C hC _
    refine ⟨C, ⟨F, hF, hC⟩, Or.inl ?_⟩
    exact Set.inter_eq_left.mpr (F.within B hB C hC)
  · intro B hB C hC hBC A hA hBA hCA
    have hBP : B ∈ P.blocks := hpart F hF ▸ hB
    have hCP : C ∈ P.blocks := hpart F hF ▸ hC
    have h1 := block_eq_of_subset P hBP hA hBA
    have h2 := block_eq_of_subset P hCP hA hCA
    exact (hBC (h1.trans h2.symm)).elim

/-- Leastness is global: an upper forest may merge the input components. -/
theorem unionForest_le_upper {P : Partition α} {Fs : Set (Forest α)}
    (hne : Fs.Nonempty) (hpart : SamePartition P Fs)
    (hcompat : ∀ B ∈ P.blocks, Laminar (UnionClades Fs B))
    {G : Forest α} (hG : ∀ F ∈ Fs, Below F G) :
    Below (unionForest P Fs hpart hcompat) G := by
  obtain ⟨F₀, hF₀⟩ := hne
  have hsame₀ := hpart F₀ hF₀
  constructor
  · intro B hB
    have hB₀ : B ∈ F₀.partition.blocks := hsame₀.symm ▸ hB
    obtain ⟨A, hA, hBA, _⟩ := (hG F₀ hF₀).1 B hB₀
    refine ⟨A, hA, hBA, ?_⟩
    rintro C ⟨F, hF, hCF⟩ hactive
    have hBF : B ∈ F.partition.blocks := (hpart F hF).symm ▸ hB
    obtain ⟨A', hA', hBA', hdisplay⟩ := (hG F hF).1 B hBF
    obtain ⟨x, hx⟩ := P.nonempty B hB
    have hAA' := block_eq_of_mem G.partition hA hA' (hBA hx) (hBA' hx)
    subst A'
    exact hdisplay C hCF hactive
  · intro B hB C hC hBC A hA hBA hCA
    exact (hG F₀ hF₀).2 B (hsame₀.symm ▸ hB)
      C (hsame₀.symm ▸ hC) hBC A hA hBA hCA

/-- Exact decision criterion for any nonempty family with one component partition. -/
theorem fixedPartition_iff {P : Partition α} {Fs : Set (Forest α)}
    (hne : Fs.Nonempty) (hpart : SamePartition P Fs) (r : Set α → α)
    (hr : ∀ B ∈ P.blocks, r B ∈ B) (hroot : RootedAt Fs r)
    (hproper : ProperClades Fs) :
    HasUpper Fs ↔ ∀ B ∈ P.blocks, Laminar (UnionClades Fs B) := by
  constructor
  · exact upper_forces_union_laminar hpart r hr hroot hproper
  · intro hcompat
    exact ⟨unionForest P Fs hpart hcompat, fun _ hF => below_unionForest hpart hcompat hF⟩

end ForestUpper

namespace ForestUpper
variable {α : Type*}

/-- Four-intersection split compatibility, in the source paper's sense. -/
def SplitCompatible (B C D : Set α) : Prop :=
  Apart C D ∨ Apart C (B \ D) ∨ Apart (B \ C) D ∨ Apart (B \ C) (B \ D)

/-- The common-root convention turns ordinary split compatibility into laminarity. -/
theorem rooted_split_compatible_iff {B C D : Set α} {r : α}
    (hC : C ⊆ B) (hD : D ⊆ B) (hrB : r ∈ B) (hrC : r ∉ C) (hrD : r ∉ D) :
    SplitCompatible B C D ↔ (C ⊆ D ∨ D ⊆ C ∨ Apart C D) := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact Or.inr (Or.inr h)
    · left
      intro x hx
      by_contra hn
      exact h x hx ⟨hC hx, hn⟩
    · right; left
      intro x hx
      by_contra hn
      exact h x ⟨hD hx, hn⟩ hx
    · exact (h r ⟨hrB, hrC⟩ ⟨hrB, hrD⟩).elim
  · intro h
    rcases h with h | h | h
    · exact Or.inr (Or.inl (fun x hx hy => hy.2 (h hx)))
    · exact Or.inr (Or.inr (Or.inl (fun x hx hy => hx.2 (h hy))))
    · exact Or.inl h

end ForestUpper
