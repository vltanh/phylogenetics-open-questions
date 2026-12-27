module

public import QuartetBlob.Lift

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

variable {cap a b c i k j : ℕ} {L R P : Drawing}

lemma hybrid_iff : i ∈ hybrids P ↔ ∃ d ∈ P, d.2 = 2*i+1 := by
  constructor
  · rintro h
    obtain ⟨d,hd,hv⟩ := mem_image.mp h
    obtain ⟨hp,odd⟩ := mem_filter.mp hd
    exact ⟨d,hp,by omega⟩
  rintro ⟨d,hd,g⟩
  exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,by omega⟩,by omega⟩

lemma hybrid_side : i ∈ hybrids {(a,b)} ↔ b = 2*i+1 := by simp [hybrid_iff]

lemma last_side (r : Region cap a b P k) : (a,b) ∈ P := by
  cases r <;> simp

lemma hybrid_union (r : Region cap c b R k) :
    hybrids (insert (a,b) (L ∪ R)) = hybrids L ∪ hybrids R := by
  ext t
  simp only [mem_union,hybrid_iff]
  constructor
  · rintro ⟨d,hd,eq⟩
    rcases mem_insert.mp hd with rfl|h
    · exact Or.inr ⟨(c,b),last_side r,eq⟩
    rcases mem_union.mp h with p|p
    · exact Or.inl ⟨d,p,eq⟩
    exact Or.inr ⟨d,p,eq⟩
  rintro (⟨d,hd,eq⟩|⟨d,hd,eq⟩)
  · exact ⟨d,mem_insert_of_mem (mem_union_left _ hd),eq⟩
  exact ⟨d,mem_insert_of_mem (mem_union_right _ hd),eq⟩

lemma hybrid_disjoint (l : Region cap a c L j) (r : Region cap c b R k) :
    Disjoint (hybrids L) (hybrids R) := by
  rw [disjoint_left]
  intro i x y
  obtain ⟨d,hd,e⟩ := hybrid_iff.mp x
  obtain ⟨f,hf,g⟩ := hybrid_iff.mp y
  obtain ⟨_,_,_,_⟩ := (segment_bounds l).2 _ hd
  obtain ⟨_,_,_,_⟩ := (segment_bounds r).2 _ hf
  omega

lemma sides_count (r : Region cap a b P k) :
    k + a/2 = b/2 + (hybrids P).card := by
  induction r with
  | @border a b h =>
    unfold Border at h
    by_cases even : b%2 = 0
    · have eq : hybrids {(a,b)} = ∅ := by
        ext i
        simp only [hybrid_side,notMem_empty,iff_false]
        omega
      rw [eq,card_empty]
      omega
    have eq : hybrids {(a,b)} = {b/2} := by
      ext i
      rw [hybrid_side,mem_singleton]
      omega
    rw [eq,card_singleton]
    omega
  | join l r u i j =>
    rw [hybrid_union r,card_union_of_disjoint (hybrid_disjoint l r)]
    omega

theorem hybrid_count {P : Drawing} {k : ℕ} (p : Polygon n P k) :
    n + (hybrids P).card = k + 1 := by
  obtain ⟨cap,h,r⟩ := p
  have := sides_count r
  unfold FullRange at h
  omega

end QuartetBlobProof
