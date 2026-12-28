module

public import BlobAmplification.OneError

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

open Finset

variable {L R : Finset α}

theorem split_cover {q : Finset α} (hu : q ⊆ L ∪ R) :
    (q ∩ L) ∪ (q ∩ R) = q := by
  ext x
  have hx := @hu x
  simp only [mem_union, mem_inter] at *
  tauto

theorem split_card (hd : Disjoint L R) {q : Finset α} (hu : q ⊆ L ∪ R) :
    (q ∩ L).card + (q ∩ R).card = q.card := by
  rw [← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),split_cover hu]

theorem slice_pairs (hd : Disjoint L R) (p : Finset α × Finset α)
    (hp : p ∈ L.powersetCard 2 ×ˢ R.powersetCard 2) :
    (p.1 ∪ p.2) ∩ L = p.1 ∧ (p.1 ∪ p.2) ∩ R = p.2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have hL := (mem_powersetCard.mp ha).1
  have hR := (mem_powersetCard.mp hb).1
  constructor <;> ext x <;>
    have h₁ := @hL x <;> have h₂ := @hR x <;>
    have h₃ := @disjoint_left.mp hd x <;>
    simp only [mem_inter, mem_union] <;> tauto

/-- `thm:one` The resolved rows correspond to pairs from opposite sides. -/
theorem missing_count (hd : Disjoint L R) :
    (quartets (L ∪ R) \ polytomySeeds L R).card = L.card.choose 2 * R.card.choose 2 := by
  rw [← card_powersetCard,← card_powersetCard,← card_product]
  apply card_bij' (fun q _ => (q ∩ L,q ∩ R)) (fun p _ => p.1 ∪ p.2)
  · intro q hq
    obtain ⟨hqin,hout⟩ := mem_sdiff.mp hq
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hqin
    have h := split_card hd hsub
    have hsmall : (q ∩ L).card < 3 ∧ (q ∩ R).card < 3 := by
      simpa [polytomySeeds,hqin] using hout
    exact mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨inter_subset_right,by dsimp; omega⟩,
       mem_powersetCard.mpr ⟨inter_subset_right,by dsimp; omega⟩⟩
  · intro p hp
    obtain ⟨hl,hr⟩ := slice_pairs hd p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hL,hc⟩ := mem_powersetCard.mp ha
    obtain ⟨hR,hd'⟩ := mem_powersetCard.mp hb
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union hL hR,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hd.mono hL hR),hc,hd']
    · simp [polytomySeeds,hl,hr,hc,hd']
  · exact fun _ hq => split_cover (mem_powersetCard.mp (mem_sdiff.mp hq).1).1
  · exact fun p hp => Prod.ext (slice_pairs hd p hp).1 (slice_pairs hd p hp).2

/-- `thm:one` False outputs include all of those rows, with exactly one initial error. -/
theorem false_output (T : Table α) (hd : Disjoint L R) {a b d e : α}
    (ha : a ∈ L) (hb : b ∈ L) (hdR : d ∈ R) (heR : e ∈ R)
    (hab : a ≠ b) (hde : d ≠ e) :
    let I := insert ({a,b,d,e} : Finset α) (polytomySeeds L R)
    let O := closure (L ∪ R) T I
    (O \ polytomySeeds L R).card = L.card.choose 2 * R.card.choose 2 ∧
    (O \ I).card = L.card.choose 2 * R.card.choose 2 - 1 := by
  obtain ⟨hout,hfull⟩ := one_false_seed_collapse T hd ha hb hdR heR hab hde
  have hmem := mem_sdiff.mpr ⟨two_two_valid hd ha hb hdR heR hab hde,hout⟩
  dsimp only
  rw [hfull,sdiff_insert,card_erase_of_mem hmem,missing_count hd]
  exact ⟨rfl,rfl⟩

end BlobAmplification
