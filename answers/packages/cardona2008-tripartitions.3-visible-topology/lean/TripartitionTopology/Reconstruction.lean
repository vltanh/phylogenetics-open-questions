module

public import TripartitionTopology.Quotient

@[expose] public section

open Finset
open scoped Classical

namespace TripartitionTopology

variable {n : ℕ} {N M : Network n}

private theorem profile_keys_of_iso (hN : N.Valid) (hM : M.Valid)
    (f : N.VisibleClass ≃ M.VisibleClass) (hf : IsQuotientIso N M f) :
    ∀ P, (f P).val = P.val := by
  have htransport (R : N.VisibleClass → N.VisibleClass → Prop)
      (S : M.VisibleClass → M.VisibleClass → Prop)
      (hRS : ∀ P Q, R P Q ↔ S (f P) (f Q)) (i : Fin n) (P : N.VisibleClass) :
      (∃ Q, R P Q ∧ N.markedIn i Q) ↔ (∃ Q, S (f P) Q ∧ M.markedIn i Q) := by
    constructor
    · rintro ⟨Q, hr, hm⟩
      exact ⟨f Q, (hRS P Q).mp hr, (hf.2.2.1 i Q).mp hm⟩
    · rintro ⟨Q, hr, hm⟩
      refine ⟨f.symm Q, (hRS P _).mpr ?_, (hf.2.2.1 i _).mpr ?_⟩
      · simpa only [f.apply_symm_apply] using hr
      · simpa only [f.apply_symm_apply] using hm
  intro P
  apply Prod.ext <;> apply Finset.ext <;> intro i
  · rw [← recover_reachability_labels hM, ← recover_reachability_labels hN]
    exact (htransport N.classReaches M.classReaches hf.1 i P).symm
  · rw [← recover_domination_labels hM, ← recover_domination_labels hN]
    exact (htransport N.classDominates M.classDominates hf.2.1 i P).symm

private theorem weight_zero_iff (K : Profile n) :
    N.arcWeight K = 0 ↔ K ∉ N.arcSupport := by
  change N.arcWeight K = 0 ↔ ¬ 0 < N.arcWeight K
  omega

private theorem has_ideal_iff (hn : 0 < n) (hN : N.Valid) (I : Set N.VisibleClass) :
    N.HasIdeal I ↔ ∃ C, I = idealFor N C ∧ (C, ∅) ∈ N.arcSupport := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨N.cluster v, invisible_ideal_eq hN v, (invisible_support_iff hn hN _).mp ?_⟩
    exact ⟨v, hv, invisible_ideal_eq hN v⟩
  · rintro ⟨C, rfl, hC⟩
    exact (invisible_support_iff hn hN C).mpr hC

private theorem support_of_iso (hn : 0 < n) (hN : N.Valid) (hM : M.Valid)
    {f : N.VisibleClass ≃ M.VisibleClass} (hf : IsQuotientIso N M f) :
    N.arcSupport = M.arcSupport := by
  have hp := profile_keys_of_iso hN hM f hf
  ext K
  by_cases ha : K.2.Nonempty
  · have hchar {G : Network n} (hG : G.Valid) :
        K ∈ G.arcSupport ↔ (∃ P : G.VisibleClass, P.val = K) ∧
          (K ≠ rootKey n ∨ G.rootClassHasOtherVertex) := by
      constructor
      · intro hK
        refine ⟨⟨⟨K, (visible_key_iff hn hG K).mpr ⟨ha, Or.inl hK⟩⟩, rfl⟩, ?_⟩
        by_cases hk : K = rootKey n
        · exact Or.inr ((root_flag_iff hG).mpr (hk ▸ hK))
        · exact Or.inl hk
      · rintro ⟨⟨P, rfl⟩, hc | hc⟩
        · exact ((visible_key_iff hn hG P.val).mp P.property).2.resolve_right hc
        · rcases ((visible_key_iff hn hG P.val).mp P.property).2 with hs | he
          · exact hs
          · exact he ▸ (root_flag_iff hG).mp hc
    have hex : (∃ P : N.VisibleClass, P.val = K) ↔ (∃ Q : M.VisibleClass, Q.val = K) := by
      constructor
      · rintro ⟨P, hP⟩
        exact ⟨f P, (hp P).trans hP⟩
      · rintro ⟨Q, hQ⟩
        exact ⟨f.symm Q, (hp _).symm.trans (by simpa only [f.apply_symm_apply] using hQ)⟩
    rw [hchar hN, hchar hM, hex, hf.2.2.2.1]
  · obtain ⟨C, A⟩ := K
    change ¬ A.Nonempty at ha
    obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ha
    rw [← invisible_support_iff hn hN, ← invisible_support_iff hn hM,
      ← image_ideal f hp C, hf.2.2.2.2]

private def visible_equiv (hn : 0 < n) (hN : N.Valid) (hM : M.Valid)
    (h : N.arcSupport = M.arcSupport) : N.VisibleClass ≃ M.VisibleClass where
  toFun P := ⟨P.val, (visible_key_iff hn hM _).mpr (h ▸ (visible_key_iff hn hN _).mp P.property)⟩
  invFun Q := ⟨Q.val, (visible_key_iff hn hN _).mpr (h.symm ▸ (visible_key_iff hn hM _).mp Q.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem quotient_iso_of_support (hn : 0 < n) (hN : N.Valid) (hM : M.Valid)
    (h : N.arcSupport = M.arcSupport) : IsQuotientIso N M (visible_equiv hn hN hM h) := by
  let f := visible_equiv hn hN hM h
  have hf (P : N.VisibleClass) : (f P).val = P.val := rfl
  have hi (C : Finset (Fin n)) : f '' idealFor N C = idealFor M C := image_ideal f hf C
  change IsQuotientIso N M f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P Q
    simp only [class_reaches_formula hN, class_reaches_formula hM, hf]
  · intro P Q
    simp only [class_dominates_formula hN, class_dominates_formula hM, hf]
  · intro i Q
    unfold Network.markedIn
    rw [label_profile hN, label_profile hM, hf]
  · rw [root_flag_iff hN, root_flag_iff hM, h]
  · intro I
    rw [has_ideal_iff hn hN, has_ideal_iff hn hM, h]
    constructor
    · rintro ⟨C, rfl, hs⟩
      exact ⟨C, hi C, hs⟩
    · rintro ⟨C, he, hs⟩
      exact ⟨C, f.injective.image_injective (he.trans (hi C).symm), hs⟩

theorem arc_sets_iff_quotient_iso {n : ℕ} (hn : 0 < n)
    (N M : Network n) (hN : N.Valid) (hM : M.Valid) :
    N.arcSupport = M.arcSupport ↔
      ∃ f : N.VisibleClass ≃ M.VisibleClass, IsQuotientIso N M f := by
  constructor
  · intro h
    exact ⟨visible_equiv hn hN hM h, quotient_iso_of_support hn hN hM h⟩
  · rintro ⟨f, hf⟩
    exact support_of_iso hn hN hM hf

theorem ideal_weight_eq (hN : N.Valid) (C : Finset (Fin n)) :
    N.idealWeight (idealFor N C) = N.arcWeight (C, ∅) := by
  unfold Network.idealWeight Network.arcWeight
  apply sum_congr rfl
  intro v _
  have he : (¬ N.Visible v ∧ N.invisibleIdeal v = idealFor N C) ↔ N.profile v = (C, ∅) := by
    rw [invisible_ideal_eq hN v, (idealFor_injective hN).eq_iff]
    constructor
    · rintro ⟨hv, hc⟩
      exact Prod.ext hc (Finset.not_nonempty_iff_eq_empty.mp hv)
    · intro h
      exact ⟨Finset.not_nonempty_iff_eq_empty.mpr (congrArg Prod.snd h), congrArg Prod.fst h⟩
  simp only [he]

private theorem ideal_weight_zero (I : Set N.VisibleClass)
    (h : ¬ N.HasIdeal I) : N.idealWeight I = 0 := by
  unfold Network.idealWeight
  apply sum_eq_zero
  intro v _
  exact ite_eq_right (fun hv => h ⟨v, hv⟩)

theorem arc_multisets_iff_weighted_quotient_iso {n : ℕ} (hn : 0 < n)
    (N M : Network n) (hN : N.Valid) (hM : M.Valid) :
    N.arcWeight = M.arcWeight ↔
      ∃ f : N.VisibleClass ≃ M.VisibleClass, IsWeightedQuotientIso N M f := by
  constructor
  · intro hw
    have hs : N.arcSupport = M.arcSupport := by simp only [Network.arcSupport, hw]
    let f := visible_equiv hn hN hM hs
    have hf : IsQuotientIso N M f := quotient_iso_of_support hn hN hM hs
    have hp (P : N.VisibleClass) : (f P).val = P.val := rfl
    refine ⟨f, hf, fun P => ?_, fun I => ?_⟩
    · rw [hw, hp]
    · by_cases hi : N.HasIdeal I
      · obtain ⟨C, rfl, _⟩ := (has_ideal_iff hn hN I).mp hi
        rw [image_ideal f hp, ideal_weight_eq hN, ideal_weight_eq hM, hw]
      · rw [ideal_weight_zero I hi, ideal_weight_zero (f '' I) (fun hm => hi ((hf.2.2.2.2 I).mpr hm))]
  · rintro ⟨f, hf, hv, hi⟩
    have hp := profile_keys_of_iso hN hM f hf
    have hs := support_of_iso hn hN hM hf
    funext K
    by_cases ha : K.2.Nonempty
    · by_cases hk : K ∈ N.arcSupport
      · let P : N.VisibleClass := ⟨K, (visible_key_iff hn hN _).mpr ⟨ha, Or.inl hk⟩⟩
        simpa only [hp] using hv P
      · have hk' : K ∉ M.arcSupport := hs ▸ hk
        rw [weight_zero_iff K |>.mpr hk, weight_zero_iff K |>.mpr hk']
    · obtain ⟨C, A⟩ := K
      change ¬ A.Nonempty at ha
      obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ha
      have he := hi (idealFor N C)
      rw [image_ideal f hp, ideal_weight_eq hN, ideal_weight_eq hM] at he
      exact he

end TripartitionTopology
