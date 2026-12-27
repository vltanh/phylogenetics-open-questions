module

public import QuartetBlob.Recovery
public import QuartetBlob.Copy
public import QuartetBlob.Length

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

variable {X : Type} [NeZero n] {q : Oracle X} {index : Gap n ≃ X} {P : Entry}

lemma layout_iff : Layout q index P ↔ Realizes (Numbered q index) P := by
  constructor
  · rintro ⟨poly,matchRows⟩
    refine ⟨poly,?_⟩
    intro a b c d ab ac ad bc bd cd
    have h : Spaced a b c d := ⟨ab,ac,ad,bc,bd,cd⟩
    exact (exists_congr (fun w => (copy_projection poly w h).symm)).trans (matchRows _ _ _ _ h)
  rintro ⟨poly,matchRows⟩
  refine ⟨poly,?_⟩
  intro a b c d h
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  exact (exists_congr (fun w => copy_projection poly w ⟨ab,ac,ad,bc,bd,cd⟩)).trans
    (matchRows _ _ _ _ ab ac ad bc bd cd)

lemma transport (h : Realizes (Numbered q index) P) (a c : Gap n) :
    Opposite q (index a) (index c) ↔ Opposite (fromChoices P.1) a c := by
  constructor
  · rintro ⟨b,d,ab,ac,ad,bc,bd,cd,u,v⟩
    obtain ⟨b,rfl⟩ := index.surjective b
    obtain ⟨d,rfl⟩ := index.surjective d
    simp only [ne_eq,Equiv.apply_eq_iff_eq] at ab ac ad bc bd cd
    exact ⟨b,d,ab,ac,ad,bc,bd,cd,(h.2 _ _ _ _ ab ac ad bc bd cd).mpr u,
      (h.2 _ _ _ _ ad ac ab (Ne.symm cd) (Ne.symm bd) (Ne.symm bc)).mpr v⟩
  rintro ⟨b,d,ab,ac,ad,bc,bd,cd,u,v⟩
  exact ⟨index b,index d,index.injective.ne ab,index.injective.ne ac,index.injective.ne ad,
    index.injective.ne bc,index.injective.ne bd,index.injective.ne cd,
    (h.2 _ _ _ _ ab ac ad bc bd cd).mp u,(h.2 _ _ _ _ ad ac ab (Ne.symm cd) (Ne.symm bd) (Ne.symm bc)).mp v⟩

theorem labeled_order (h : Layout q index P) : Compatible q index := by
  intro a c
  have v := layout_iff.mp h
  rw [←polygon_order h.1]
  unfold neighbors
  simp only [ne_eq,Equiv.apply_eq_iff_eq,transport v]

theorem labeled_recovery (hn : 4 ≤ n) (q : Oracle X) (index : Gap n ≃ X) :
    (∃ P, recover (Numbered q index) = some P) ↔ ∃ P, Layout q index P := by
  rw [recovery_complete hn]
  exact exists_congr (fun _ => layout_iff.symm)

theorem minimum_hybrids (hn : 4 ≤ n) (h : recover (Numbered q index) = some P) :
    Layout q index P ∧ ∀ R, Layout q index R → (hybrids P.1).card ≤ (hybrids R.1).card := by
  obtain ⟨p,low⟩ := recovery_sound hn h
  refine ⟨layout_iff.mpr p,?_⟩
  intro R r
  have := low R (layout_iff.mp r)
  have := hybrid_count p.1
  have := hybrid_count r.1
  omega

end QuartetBlobProof
