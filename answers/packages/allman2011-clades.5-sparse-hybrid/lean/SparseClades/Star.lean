module

public import SparseClades.StarDefs
public import SparseClades.Sparse

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset

variable {α : Type*} [DecidableEq α]
variable {U A : Finset α} {S H : Family α} {p : Table α}

/-- Equation (5) of Allman, Degnan and Rhodes, in clade-count form. -/
theorem mean_star {Γ : Type*} [Fintype Γ] (L : GeneLaw S Γ) (U : Finset α) (a c : α) :
    starDistance U S (population L) a c =
      weightedMean L.w (fun g => treeDistance U (L.trees g) a c) := by
  have mass : pairMass S (population L) a c =
      ∑ i, L.w i * ((L.trees i).filter (fun D => a ∈ D ∧ c ∈ D)).card := by
    unfold pairMass population empirical
    rw [← sum_filter, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum, sum_boole]
    have eq : (S.filter (fun D => a ∈ D ∧ c ∈ D)).filter (fun D => D ∈ L.trees i) =
        (L.trees i).filter (fun D => a ∈ D ∧ c ∈ D) := by
      ext D
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨L.subset i h.1,h.2⟩,h.1⟩⟩
    rw [eq]
  unfold starDistance weightedMean treeDistance
  rw [mass]
  simp_rw [mul_left_comm (L.w _) (2:ℝ), mul_sub (L.w _)]
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, L.unit, one_mul]

theorem context_card (hA : A ⊆ U) (c : α) (hc : c ∈ U \ A) :
    (contexts U A c).card = 2 ^ (U.card - A.card - 1) := by
  let R := ((U \ A).erase c).powerset
  have eq : contexts U A c = R.image (insert c) := by
    ext C
    constructor
    · intro h
      obtain ⟨hR,hc'⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨C.erase c, mem_powerset.mpr ?_, insert_erase hc'⟩
      exact erase_subset_erase c (mem_powerset.mp hR)
    · intro h
      obtain ⟨D,hD,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hc
        (Subset.trans (mem_powerset.mp hD) (erase_subset _ _))),mem_insert_self _ _⟩
  have inj : Set.InjOn (insert c) (↑R : Set (Finset α)) := by
    intro C hC D hD h
    have nc : c ∉ C := fun hx => notMem_erase _ _ (mem_powerset.mp hC hx)
    have nd : c ∉ D := fun hx => notMem_erase _ _ (mem_powerset.mp hD hx)
    simpa only [erase_insert nc,erase_insert nd] using congrArg (fun T : Finset α => T.erase c) h
  rw [eq, card_image_of_injOn inj, show R = ((U \ A).erase c).powerset from rfl, card_powerset, card_erase_of_mem hc,
    card_sdiff_of_subset hA]

theorem aggregate_bucket (hs : S ⊆ universeClades U) (p : Table α)
    (a c : α) (hc : c ∉ A) :
    (∑ C ∈ contexts U A c, bucket S p A C a) = pairMass S p a c := by
  unfold bucket pairMass
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  by_cases hd : c ∈ D
  · have sub : D ⊆ U := mem_powerset.mp (mem_filter.mp (hs hD)).1
    have ctx : D \ A ∈ contexts U A c := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,mem_sdiff.mpr ⟨hd,hc⟩⟩
      exact fun i hi => mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    rw [sum_eq_single_of_mem (D \ A) ctx]
    · simp [hd]
    intro C _ hne
    simp [Ne.symm hne]
  · rw [ite_eq_right (fun h => hd h.2)]
    apply sum_eq_zero
    intro C hC
    have ne : D \ A ≠ C := by
      intro eq
      have hc' := (mem_filter.mp hC).2
      rw [← eq] at hc'
      exact hd (mem_sdiff.mp hc').1
    simp [ne]

theorem aggregate_invariant (hs : S ⊆ universeClades U) (p : Table α)
    (a b c : α) (hc : c ∉ A) :
    (∑ C ∈ contexts U A c, invariant S p A C a b) =
      (starDistance U S p b c - starDistance U S p a c) / 2 := by
  simp_rw [grouped_identity]
  rw [sum_sub_distrib, aggregate_bucket hs p a c hc, aggregate_bucket hs p b c hc]
  unfold starDistance
  ring

theorem residual_lower (hs : S ⊆ universeClades U) (p : Table α)
    (ha : A ∈ S) (a b c : α) (haa : a ∈ A) (hba : b ∈ A) (hab : a ≠ b) (hc : c ∈ U \ A) :
    ∃ C, Admissible U A C a b ∧ c ∈ C ∧
      (starDistance U S p b c - starDistance U S p a c) / 2 /
        (2 : ℝ) ^ (U.card - A.card - 1) ≤ invariant S p A C a b := by
  obtain ⟨hAU,hlo,hhi⟩ := mem_filter.mp (hs ha)
  have sub : A ⊆ U := mem_powerset.mp hAU
  have ne : (contexts U A c).Nonempty :=
    ⟨U \ A, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc⟩⟩
  by_contra! hf
  let q := (starDistance U S p b c - starDistance U S p a c) / 2
  let N := (2 : ℝ) ^ (U.card - A.card - 1)
  have h : (∑ C ∈ contexts U A c, invariant S p A C a b) <
      ∑ _ ∈ contexts U A c, q / N := by
    apply sum_lt_sum_of_nonempty ne
    intro C hC
    obtain ⟨hsub,hc'⟩ := mem_filter.mp hC
    exact hf C ⟨sub,hlo,hhi,mem_powerset.mp hsub,⟨c,hc'⟩,haa,hba,hab⟩ hc'
  rw [aggregate_invariant hs p a b c (mem_sdiff.mp hc).2, sum_const, nsmul_eq_mul,
    context_card sub c hc, Nat.cast_pow, Nat.cast_ofNat] at h
  have nn : N ≠ 0 := by unfold N; positivity
  simp [mul_div_cancel₀ _ nn, q, N] at h

theorem crossing_triple (hs : S ⊆ universeClades U) (ht : MaximalTree S H)
    (ha : A ∈ S) (hn : A ∉ H) :
    ∃ B ∈ H, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ U \ A,
      a ∈ B ∧ c ∈ B ∧ b ∉ B ∧ a ≠ b ∧ a ≠ c := by
  have bad : ¬ ∀ B ∈ H, Compatible A B := fun all => hn (ht.2.2 A ha all)
  push Not at bad
  obtain ⟨B,hB,ncomp⟩ := bad
  have sub : B ⊆ U := mem_powerset.mp (mem_filter.mp (hs (ht.1 hB))).1
  obtain ⟨a,haa,hab⟩ := not_disjoint_iff.mp (show ¬ Disjoint A B from fun h => ncomp (.inl h))
  obtain ⟨b,hba,hbb⟩ := Finset.not_subset.mp (show ¬ A ⊆ B from fun h => ncomp (.inr (.inl h)))
  obtain ⟨c,hcb,hca⟩ := Finset.not_subset.mp (show ¬ B ⊆ A from fun h => ncomp (.inr (.inr h)))
  exact ⟨B,hB,a,haa,b,hba,c,mem_sdiff.mpr ⟨sub hcb,hca⟩,hab,hcb,hbb,
    fun h => hbb (h ▸ hab),fun h => hca (h ▸ haa)⟩

theorem star_separation (hs : S ⊆ universeClades U) (ht : MaximalTree S H)
    (fit : StarFit U S H p) (ha : A ∈ S) (hn : A ∉ H) :
    ∃ C a b c, Admissible U A C a b ∧ c ∈ C ∧
      0 < (starDistance U S p b c - starDistance U S p a c) / 2 /
        (2 : ℝ) ^ (U.card - A.card - 1) ∧
      (starDistance U S p b c - starDistance U S p a c) / 2 /
        (2 : ℝ) ^ (U.card - A.card - 1) ≤ invariant S p A C a b := by
  obtain ⟨B,hB,a,haa,b,hba,c,hc,hA,hC,hB',hab,hac⟩ := crossing_triple hs ht ha hn
  obtain ⟨C,had,hc',hu⟩ := residual_lower hs p ha a b c haa hba hab hc
  have au : A ⊆ U := mem_powerset.mp (mem_filter.mp (hs ha)).1
  have pos := sub_pos.mpr (fit B hB a hA c hC hac b (au hba) hB')
  exact ⟨C,a,b,c,had,hc',by positivity,hu⟩

theorem star_signal (h : StarModel U S H p) : Signal U S H p 0 := by
  refine ⟨h.binary.1,h.binary.2.1,h.positive,h.safe,h.zero,?_⟩
  intro A ha hn
  obtain ⟨C,a,b,c,had,_,hp,hg⟩ := star_separation h.members h.binary h.fit ha hn
  exact ⟨C,a,b,had,by rw [mul_zero]; exact (hp.trans_le hg).trans_le (le_abs_self _)⟩

theorem star_characterization (h : StarModel U S H p) (ha : A ∈ S) :
    Pass U S p A 0 ↔ A ∈ H := by
  have sig := star_signal h
  constructor
  · intro pass
    by_contra hn
    obtain ⟨C,a,b,had,hg⟩ := sig.gap A ha hn
    rw [mul_zero] at hg
    exact (not_lt_of_ge (pass C a b had)) hg
  · intro yes C a b had
    simp [sig.zero A yes C a b had]

end SparseClades
