module

public import QuartetBlob.Window

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable [NeZero n] {a b : ℕ}

def options (n : ℕ) [NeZero n] (t : ℕ) : Finset (Gap n) :=
  {pos n (t/2),pos n ((t+1)/2)}

lemma possibilities {t : ℕ} {x : Gap n} (p : possible n t x) : x ∈ options n t := by
  obtain ⟨w,rfl⟩ := p
  have h := lifting w t
  simp only [options,mem_insert,mem_singleton]
  have eq : lift w t = t/2 ∨ lift w t = (t+1)/2 := by omega
  exact eq.imp (congrArg (pos n)) (congrArg (pos n))

lemma option_limit (n t : ℕ) [NeZero n] : (options n t).card ≤ 2 := by
  unfold options
  exact (card_insert_le _ _).trans (by simp)

lemma adjacent_options {t : ℕ} {x y : Gap n} (ht : t < 2*n)
    (p : possible n t x) (q : possible n t y) (h : nontrivial (x,y)) : False := by
  obtain ⟨u,rfl⟩ := p
  obtain ⟨v,rfl⟩ := q
  have g := lifting u t
  have f := lifting v t
  have := pos_values (lift u t) (show lift u t ≤ n by omega)
  have := pos_values (lift v t) (show lift v t ≤ n by omega)
  simp only [nontrivial] at h
  unfold Gap at *
  omega

lemma tiny_wall (ha : a < 2*n) (hb : b < 2*n) : (wall n a b).card ≤ 4 := by
  let l := options n a
  let r := options n b
  let tc := (l ×ˢ r).image (fun p => key p.1 p.2)
  have sub : wall n a b ⊆ tc := by
    intro e he
    obtain ⟨ne,h⟩ := wall_iff.mp he
    rcases h _ (Or.inl rfl) with p|p <;> rcases h _ (Or.inr rfl) with q|q
    · exact False.elim (adjacent_options ha p q ne)
    · exact mem_image.mpr ⟨(e.1,e.2),mem_product.mpr ⟨possibilities p,possibilities q⟩,
        by simp [key,min_eq_left ne.1.le,max_eq_right ne.1.le]⟩
    · exact mem_image.mpr ⟨(e.2,e.1),mem_product.mpr ⟨possibilities q,possibilities p⟩,
        by simp [key,min_eq_right ne.1.le,max_eq_left ne.1.le]⟩
    exact False.elim (adjacent_options hb p q ne)
  have h : tc.card ≤ (l ×ˢ r).card := card_image_le
  rw [card_product] at h
  exact (card_le_card sub).trans (h.trans (Nat.mul_le_mul (option_limit _ _) (option_limit _ _)))

end QuartetBlobProof
