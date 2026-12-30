module

public import StrandFibres.Example
public import StrandFibres.Operations

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StrandFibres

theorem cherry_small : cherry ≠ Set.univ := by
  intro h
  have hm : (2:Taxa) ∈ cherry := h.symm ▸ Set.mem_univ 2
  exact hm rfl

theorem trio_alts (x y : Taxa) :
    trioCommon x y = Set.univ ∨ trioCommon x y = cherry ∨ trioCommon x y = {x} := by
  unfold trioCommon
  split
  · exact .inr (.inr rfl)
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

theorem trio_shape : ∃ G : Canopy Taxa, G.common = trioCommon := by
  refine ⟨⟨trioCommon,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro x y
    unfold trioCommon
    split
    · exact Set.mem_singleton x
    split
    · exact And.left ‹_ ∧ _›
    exact Set.mem_univ _
  · intro x y
    by_cases hx : x = y
    · rw [hx]
    · simp only [trioCommon,ite_eq_right hx,ite_eq_right (Ne.symm hx),and_comm]
  · intro x
    simp [trioCommon]
  · intro x y u v h₁ h₂
    rcases trio_alts u v with h|h|h <;> rw [h] at h₁ h₂ ⊢
    · exact Set.subset_univ _
    · by_cases he : x = y
      · rw [show trioCommon x y = {x} by simp [trioCommon,he]]
        exact Set.singleton_subset_iff.mpr h₁
      · simp [trioCommon,he,h₁,h₂]
    · rw [Set.mem_singleton_iff] at h₁ h₂
      simp [trioCommon,h₁,h₂]
  · intro x y u v z hz hw
    rcases trio_alts x y with h|h|h <;> rw [h] at hz ⊢
    · exact Or.inr (Set.subset_univ _)
    · rcases trio_alts u v with g|g|g <;> rw [g] at hw ⊢
      · exact Or.inl (Set.subset_univ _)
      · exact Or.inl (Set.Subset.refl _)
      · rw [Set.mem_singleton_iff] at hw
        exact Or.inr (Set.singleton_subset_iff.mpr (hw ▸ hz))
    · rw [Set.mem_singleton_iff] at hz
      exact Or.inl (Set.singleton_subset_iff.mpr (hz ▸ hw))
  · intro x
    by_cases h : x = 2
    · subst x
      exact ⟨0,by decide,by simp [trioCommon,cherry]⟩
    · exact ⟨2,h,by simp [trioCommon,h,cherry]⟩

theorem trio_admissible (G : Canopy Taxa) (hg : G.common = trioCommon) :
    Admissible complement (trioProcess G) := by
  obtain ⟨hp,_,hs,hr,_,hm,hc,_⟩ := edge_witness
  refine ⟨hp,hs,?_,?_,?_,?_⟩
  · intro C _
    simp [trioProcess,trioPath]
  · intro C D _ _ _
    change Regular (trioPath C D) ∧ SymmetricUnder _ (trioPath C D)
    unfold trioPath
    split
    · exact neutral _
    split
    · exact channel_product _ _ _ hr hr hc hc
    · exact ⟨hr,hc⟩
  · intro C D hC hD hd
    change trioPath Set.univ D = serial (trioPath Set.univ C) (trioPath C D)
    obtain ⟨x,y,he⟩ := hC
    change G.common x y = C at he
    rw [hg] at he
    rcases trio_alts x y with h|h|h <;> rw [← he,h] at hd ⊢
    · rw [show trioPath Set.univ Set.univ = identityTable DNA by simp [trioPath],id_serial]
    · by_cases h' : D = cherry
      · rw [h',show trioPath cherry cherry = identityTable DNA by simp [trioPath],serial_id]
      · have hd' : Set.univ ≠ D := fun eq => cherry_small (Set.Subset.antisymm
          (Set.subset_univ _) (eq.symm ▸ hd))
        simp [trioPath,hd,hd',h',Ne.symm h',cherry_small,Ne.symm cherry_small]
    · obtain ⟨u,v,huv⟩ := hD
      have hu : u ∈ D := huv ▸ G.mem u v
      have hua := Set.mem_singleton_iff.mp (hd hu)
      have hd' := Set.Subset.antisymm hd (Set.singleton_subset_iff.mpr (hua ▸ hu))
      rw [hd',show trioPath {x} {x} = identityTable DNA by simp [trioPath],serial_id]
  · intro C D _ _ _ hn
    change Mixing (trioPath C D)
    rw [trioPath,ite_eq_right (Ne.symm hn)]
    split
    · exact mixing_serial _ _ hr hr hm
    · exact hm

theorem trio_link (G : Canopy Taxa) (C D : Set Taxa) (h : trioProbes C D) :
    link (trioProcess G) C D = edgeDNA := by
  have h₀ : (0:Taxa) ∈ cherry := by simp [cherry]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : (Set.univ : Set Taxa) ≠ {2} := by
      intro eq
      have hk : (0:Taxa) ∈ ({2} : Set Taxa) := eq ▸ Set.mem_univ 0
      exact (by decide : (0:Taxa) ≠ 2) hk
    simp [link,trioProcess,trioPath,h,cherry]
  · have h : cherry ≠ {0} := by
      intro eq
      have hk : (1:Taxa) ∈ ({0} : Set Taxa) := eq ▸ (show (1:Taxa) ∈ cherry by simp [cherry])
      exact (by decide : (1:Taxa) ≠ 0) hk
    simp [link,trioProcess,trioPath,h,h₀,cherry_small]

theorem trio_ordered (G : Canopy Taxa) (hg : G.common = trioCommon) :
    Ordered (trioProcess G) trioProbes (fun _ _ => DiagonallyLargest) := by
  have hd := edge_witness.2.2.2.2.2.2.2.1
  constructor
  · intro C hc
    have ha (D : Set Taxa) (h : trioProbes C D) :
        DiagonallyLargest (link (trioProcess G) C D) := by
      rw [trio_link G C D h]
      exact hd
    obtain ⟨x,y,he⟩ := hc
    have nc : Node (trioProcess G).shape C := ⟨x,y,he⟩
    change G.common x y = C at he
    rw [hg] at he
    rcases trio_alts x y with h|h|h <;> rw [← he,h] at ha nc ⊢
    · have hp : trioProbes Set.univ {2} := Or.inl ⟨rfl,rfl⟩
      exact .pass nc (G.single 2) (Or.inl (Set.subset_univ _)) hp (ha _ hp) (.tip 2)
    · have hp : trioProbes cherry {0} := Or.inr ⟨rfl,rfl⟩
      have h₀ : (0:Taxa) ∈ cherry := by simp [cherry]
      exact .pass nc (G.single 0) (Or.inl (Set.singleton_subset_iff.mpr h₀)) hp (ha _ hp) (.tip 0)
    · exact .tip x
  · intro C D _ _ hp σ hs
    rw [trio_link _ _ _ hp] at hs
    exact dlc_order edgeDNA σ hd hs

/-- `ex:strict` A rooted cherry violates internal asymmetry and satisfies ordered identification. -/
theorem strict_example :
    ∃ G : Canopy Taxa, G.common = trioCommon ∧ Node G cherry ∧ Branch G cherry ∧
      Admissible complement (trioProcess G) ∧
      Ordered (trioProcess G) trioProbes (fun _ _ => DiagonallyLargest) ∧
      ¬ CompositionallyAsymmetric (marginal (trioProcess G) cherry) ∧
      Generates (trioProcess G) (trioData G) ∧
      ∀ U, Admissible complement U → Ordered U trioProbes (fun _ _ => DiagonallyLargest) →
        Generates U (trioData G) → Identical (trioProcess G) U := by
  obtain ⟨G,hg⟩ := trio_shape
  have hT := trio_admissible G hg
  have oT := trio_ordered G hg
  have ht : Branch G cherry := ⟨0,1,by decide,by simp [hg,trioCommon,cherry]⟩
  have gT : Generates (trioProcess G) (trioData G) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  refine ⟨G,hg,ht.node,ht,hT,oT,?_,gT,?_⟩
  · have eq : marginal (trioProcess G) cherry = flow initialDNA edgeDNA := by
      simp [marginal,down,trioProcess,trioPath,Ne.symm cherry_small]
    rw [eq]
    exact edge_witness.2.2.2.2.2.2.2.2.2
  · intro U hu ou gu
    exact rooted_identification complement _ _ _ _ _ hT hu gT gu oT ou

end StrandFibres
