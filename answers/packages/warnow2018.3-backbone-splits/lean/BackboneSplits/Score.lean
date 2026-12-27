module
public import BackboneSplits.SourceDefs
public import BackboneSplits.Rotation

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α ι : Type*} [DecidableEq α]
variable {T B : SplitFamily α} {V C D S : Finset α} {x a b : α}

lemma projection_composes (hC : C ⊆ V) (hS : S ⊆ C) (hb : b ∈ S) (a : α) (s : Finset α) :
    restrictSplit C S b (restrictSplit V C a s) = restrictSplit V S b s := by
  ext z
  by_cases hz : z ∈ S
  · rw [oriented_mem hz hS, oriented_mem (hS hz) hC, oriented_mem (hS hb) hC,
      oriented_mem hz (hS.trans hC)]
    tauto
  simp [restrictSplit,hz]

lemma restrict_composes (hC : C ⊆ V) (hS : S ⊆ C) (hb : b ∈ S) (a : α) (T : SplitFamily α) :
    BackboneSplits.restrict C S b (BackboneSplits.restrict V C a T) =
    BackboneSplits.restrict V S b T := by
  ext d
  simp only [BackboneSplits.restrict,mem_erase,mem_image]
  constructor
  · rintro ⟨hn,_,⟨_,s,hs,rfl⟩,rfl⟩
    exact ⟨hn,s,hs,(projection_composes hC hS hb _ _).symm⟩
  rintro ⟨hn,s,hs,rfl⟩
  refine ⟨hn,_,⟨?_,s,hs,rfl⟩,projection_composes hC hS hb _ _⟩
  intro h0
  apply hn
  rw [← projection_composes hC hS hb a s,h0]
  simp [restrictSplit]

lemma score_restrict (hC : C ⊆ V) (a : α) (T : SplitFamily α)
    {I : Finset ι} {Q : ι → Source α} (hQ : ∀ i ∈ I, (Q i).leaves ⊆ C) :
    score C (BackboneSplits.restrict V C a T) I Q = score V T I Q := by
  classical
  apply sum_congr rfl
  intro i hi
  unfold matchesQuartets
  congr 1
  apply filter_congr
  intro S hS
  have hsub := (mem_powersetCard.mp hS).1.trans (hQ i hi)
  exact forall_congr' fun z => forall_congr' fun hz => by rw [restrict_composes hC hsub hz]

lemma auxiliary_bound (hx : x ∉ C) (hD : D ⊆ C) (h4 : D.card = 4)
    {R : α → Source α} (hR : ∀ e ∈ D, (R e).leaves = (insert x C).erase e)
    (T : SplitFamily α) : score (insert x C) T D R ≤ 4 * C.card.choose 4 := by
  classical
  have hh (e : α) (he : e ∈ D) :
      matchesQuartets (insert x C) T (R e) ≤ C.card.choose 4 := by
    unfold matchesQuartets
    apply (card_filter_le _ _).trans
    rw [card_powersetCard,hR e he,card_erase_of_mem (mem_insert_of_mem (hD he)),
      card_insert_of_notMem hx,Nat.add_sub_cancel]
  exact (sum_le_sum hh).trans (by simp [h4])

lemma cover_quartets (hx : x ∉ C) (hD : D ⊆ C) (h4 : D.card = 4)
    (hS : S ⊆ insert x C) (hc : S.card = 4) :
    S ⊆ C ∨ ∃ e ∈ D, S ⊆ (insert x C).erase e := by
  by_cases h : x ∈ S
  · have hne : ¬ D ⊆ S := by
      intro h'
      have hh := eq_of_subset_of_card_le h' (hc.trans h4.symm).le
      exact hx (hD (hh.symm ▸ h))
    obtain ⟨e,he,hn⟩ := not_subset.mp hne
    exact .inr ⟨_,he,fun _ hz => mem_erase.mpr ⟨fun h' => hn (h' ▸ hz),hS hz⟩⟩
  exact .inl fun _ hz => (mem_insert.mp (hS hz)).resolve_left (fun h' => h (h' ▸ hz))

lemma padded_comparison (hx : x ∉ C) (hD : D ⊆ C) (h4 : D.card = 4)
    {R : α → Source α} (hR : ∀ e ∈ D, (R e).leaves = (insert x C).erase e)
    {I : Finset ι} {Q : ι → Source α} (hQ : ∀ i ∈ I, (Q i).leaves ⊆ C)
    (hB : Binary C a B)
    (hscore : score C (BackboneSplits.restrict (insert x C) C a T) I Q < score C B I Q)
    (hdom : ∀ u v p q : ℕ, v < u → p ≤ 4 * C.card.choose 4 → q ≤ 4 * C.card.choose 4 →
      (4 * C.card.choose 4 + 1)*v + q < (4 * C.card.choose 4 + 1)*u + p) :
    ∃ U, Binary (insert x C) a U ∧ padded C x I Q D R T < padded C x I Q D R U := by
  let U := graft B x (C.erase a)
  have hu : Binary (insert x C) a U := graft_binary hB hx hB.2.2.2.2.1
  have hrest : BackboneSplits.restrict (insert x C) C a U = B := by
    rw [trace_binary hu,graft_trace hx hB.2.2.2.2.1,trace_id hB]
  have hscore' : score (insert x C) T I Q < score (insert x C) U I Q := by
    rw [← score_restrict (subset_insert x C) a T hQ,
      ← score_restrict (subset_insert x C) a U hQ,hrest]
    exact hscore
  exact ⟨_,hu,hdom _ _ _ _ hscore' (auxiliary_bound hx hD h4 hR _)
    (auxiliary_bound hx hD h4 hR _)⟩

end BackboneSplitsProof
