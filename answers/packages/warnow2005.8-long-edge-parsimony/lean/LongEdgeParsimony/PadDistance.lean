module

public import LongEdgeParsimony.PadPrivate

@[expose] public section

namespace LongEdgeParsimonyProof

open LongEdgeParsimony Finset

variable {M q b : ℕ}


theorem chain_size (s : List (Signed M)) : (chain s).card ≤ s.length - 1 := by
  induction s with
  | nil => simp [chain]
  | cons a s ih =>
    cases s with
    | nil => simp [chain]
    | cons b t =>
      rw [chain]
      apply le_trans (card_insert_le _ _)
      simp only [List.length_cons] at ih ⊢
      omega

theorem pad_upper (P : Padding M q) (d k : ℕ) (g r : Genome M) (s : List (Signed M))
    (hs : s ≠ []) (hg : g.val = s ++ PadWord P d) (hr : r.val = s ++ PadWord P k) :
    BDistance g r ≤ q+1 := by
  have hp (i : ℕ) : PadWord P i ≠ [] := by simp [pad_word]
  have hl : link s (PadWord P d) = link s (PadWord P k) := by
    simp [link, hs, pad_word]
  have hr' : link (PadWord P d) s = link (PadWord P k) s := by
    simp [link, hs, pad_word,List.getLast_append_of_ne_nil]
  rw [breakpoint_eq,adj_circle,adj_circle,hg,hr,circle_append _ _ hs (hp d),
    circle_append _ _ hs (hp k),hl,hr']
  have he : (PadWord P d).length - 1 = q+1 := by simp [pad_word,track]
  apply le_trans _ ((chain_size _).trans he.le)
  apply card_le_card
  intro f hf
  simp only [mem_sdiff,mem_union] at hf
  tauto

theorem pad_mixed (L : Layout M b) (P : Padding M q) (d k : ℕ)
    (G : Bits b → Genome M) (hG : ∀ x, (G x).val = CoreWord L x ++ PadWord P d)
    (x y : Bits b) (r : Genome M) (hr : r.val = CoreWord L y ++ PadWord P k) :
    BDistance (G x) r ≤ 2 * (changes x y).card + (if d = k then 0 else q+1) := by
  have hg := guarded_distances L _ G hG x y
  by_cases hd : d = k
  · have he : r = G y := Subtype.ext (by rw [hr,hG,hd])
    simp [he,hg.2,hd]
  rw [ite_eq_right hd]
  apply le_trans (breakpoint_triangle _ (G y) _)
  exact Nat.add_le_add hg.2.le (pad_upper P d k (G y) r _ (by simp [CoreWord]) (hG y) hr)

theorem feature_changes (L : Layout M b) (x y : Bits b) (g h : Genome M)
    (hg : ∃ t, g.val = CoreWord L x ++ t) (hh : ∃ t, h.val = CoreWord L y ++ t) :
    2 * (changes x y).card ≤ (allFeatures L ∩ (Adj g \ Adj h)).card := by
  have hi : Function.Injective (fun p : Fin b × Bool => Feature L p.1 p.2 (x p.1)) := by
    intro p r he
    have hp := feature_injective L (a₁ := (p.1,p.2,x p.1)) (a₂ := (r.1,r.2,x r.1)) he
    simp at hp
    exact Prod.ext hp.1 hp.2.1
  rw [mul_comm, ← Fintype.card_bool, ← card_univ, ← card_product]
  apply card_le_card_of_injOn _ _ hi.injOn
  intro p hp
  have hn := (mem_filter.mp (mem_product.mp hp).1).2
  exact mem_inter.mpr ⟨mem_image.mpr ⟨(p.1,p.2,x p.1),mem_univ _,rfl⟩,
    mem_sdiff.mpr ⟨(feature_at _ _ _ hg _ _ _).mpr rfl,fun hh' =>
      hn ((feature_at L y h hh _ _ _).mp hh').symm⟩⟩

/-- Breakpoint distance on a guarded cube with an odd cyclic pad. -/
theorem pad_distances {M b q : ℕ} (L : Layout M b) (P : Padding M q)
    (ho : Odd q) (d k : ℕ) (hd : d < q) (hk : k < q)
    (G : Bits b → Genome M) (hG : ∀ x, (G x).val = CoreWord L x ++ PadWord P d)
    (x y : Bits b) (r : Genome M) (hr : r.val = CoreWord L y ++ PadWord P k) :
    BDistance (G x) r = 2 * (changes x y).card + (if d = k then 0 else q+1) := by
  apply le_antisymm (pad_mixed L P d k G hG x y r hr)
  have hx : WordOK (CoreWord L x ++ PadWord P d) := by rw [← hG]; exact (G x).property
  have hc := feature_changes L x y (G x) r ⟨_,hG x⟩ ⟨_,hr⟩
  rw [breakpoint_eq]
  by_cases he : d = k
  · rw [ite_eq_left he, add_zero]
    exact hc.trans (card_le_card inter_subset_right)
  rw [ite_eq_right he]
  have hp := pad_change P (pad_ok L x P d hx).1 ho d k hd hk he (G x) r _ _ (hG x) hr
  apply le_trans (Nat.add_le_add hc hp)
  rw [← card_union_of_disjoint ((pad_disjoint L x P d hx).mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

end LongEdgeParsimonyProof
