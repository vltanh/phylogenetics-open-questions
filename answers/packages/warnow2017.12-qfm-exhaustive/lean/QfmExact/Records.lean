module

public import QfmExact.Five

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

variable {i j : Input} {m : ℕ → ℕ} {W : Side}


def Sound (X : Side) (q : Quartet) : Prop :=
  q.support ⊆ X ∧ q.support.card = 4 ∧ q.pairs.Nonempty ∧
    ∀ C ∈ q.pairs, C ⊆ q.support ∧ C.card = 2 ∧ q.support \ C ∈ q.pairs

def Regular (i : Input) : Prop := ∀ p ∈ i.quartets, Sound i.taxa p.1

theorem tree_regular (t : Tree) (m : ℕ → ℕ) : Regular (Input.ofTree t m) := by
  intro p hp
  change p ∈ ((t.taxa.powersetCard 4).toList.map fun W => (treeQuartet t W,W.prod m)) at hp
  obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hp
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_toList.mp hv)
  obtain ⟨C,hc,_⟩ := supported_pair sub sz 0
  refine ⟨sub,sz,⟨C,hc⟩,?_⟩
  intro D hd
  have pair := pair_reverse sub sz hd
  obtain ⟨⟨E,_,rfl⟩,two⟩ := (treePair _ _ _).mp hd
  exact ⟨inter_subset_right,two,pair⟩

theorem Regular.restrict (h : Regular i) (hd : d ∉ A) : Regular (i.restrict A d) := by
  intro p hp
  obtain ⟨⟨q,w⟩,hq,he⟩ := List.mem_filterMap.mp hp
  by_cases k : (q.support \ A).card ≤ 1
  · simp only [k,ite_true,Option.some.injEq] at he
    subst p
    change Sound (insert d A) (renamed A d q)
    obtain ⟨_,sz,⟨C,hc⟩,pair⟩ := h _ hq
    have inj := rename_inj hd k
    unfold Sound renamed
    refine ⟨?_,(card_image_of_injOn inj).trans sz,⟨_,mem_image_of_mem _ hc⟩,?_⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      by_cases h : x ∈ A <;> simp [rename,h]
    intro D hD
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hD
    obtain ⟨sub,two,other⟩ := pair U hu
    refine ⟨image_mono _ sub,(card_image_of_injOn (inj.mono (by exact sub))).trans two,?_⟩
    refine mem_image.mpr ⟨_,other,?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨u,v⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_image_of_mem _ u,?_⟩
      intro ht
      obtain ⟨y,hy,ey⟩ := mem_image.mp ht
      exact v (inj (sub hy) u ey ▸ hy)
    intro hz
    obtain ⟨hz,ne⟩ := mem_sdiff.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,fun u => ne (mem_image_of_mem _ u)⟩)
  simp [k] at he

theorem regular_start (h : Regular i) (prod : ProductSupports i m) (pos : PositiveMass i.taxa m)
    (sz : 4 ≤ i.taxa.card) : ∃ A, AdmissibleStart i A := by
  by_cases four : i.taxa.card = 4
  · have k := prod (fun _ => 1)
    rw [← four, powersetCard_self,sum_singleton] at k
    simp only [mul_one] at k
    have sp : 0 < (i.quartets.map (fun p => p.2)).sum := by
      rw [k]
      exact Finset.prod_pos pos
    have v : ∃ p ∈ i.quartets, 0 < p.2 := by
      by_contra! hc
      have e := List.sum_eq_zero (l := i.quartets.map (fun p => p.2)) (by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        exact Nat.eq_zero_of_le_zero (hc b hb))
      omega
    obtain ⟨p,hp,gt⟩ := v
    obtain ⟨s,sz,⟨C,hc⟩,pair⟩ := h _ hp
    obtain ⟨sc,tw,_⟩ := pair C hc
    have sub := Subset.trans sc s
    refine ⟨C,⟨sub,tw.ge,?_⟩,fun _ => lt_of_lt_of_le gt (List.le_sum_of_mem ?_)⟩
    · rw [card_sdiff_of_subset sub,four,tw]
    exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [inter_eq_left.mpr sc,hc]⟩,rfl⟩
  obtain ⟨C,hc,two⟩ := exists_subset_card_eq (show 2 ≤ i.taxa.card by omega)
  exact ⟨C,⟨hc,two.ge,by rw [card_sdiff_of_subset hc,two]; omega⟩,fun e => False.elim (four e)⟩

end QfmExact
