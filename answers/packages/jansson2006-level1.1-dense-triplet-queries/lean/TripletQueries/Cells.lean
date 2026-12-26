module
public import TripletQueries.Defs

public section
namespace TripletQueries

private def distinctCell {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Cell n :=
  ⟨{a,b,c}, by simp [Finset.card_insert_of_notMem,hab,hac,hbc]⟩

/-- One candidate cell comes from each choice of leaves in the three disjoint blocks. -/
theorem cross_block_cell_count {n : Nat} (A B C : Finset (Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ U : Finset (Cell n), U.card = A.card * B.card * C.card ∧
      ∀ q ∈ U, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, q.val = {a,b,c} := by
  classical
  let P := (A.product (B.product C)).attach
  have in_blocks (p : {x // x ∈ A.product (B.product C)}) :
      p.val.1 ∈ A ∧ p.val.2.1 ∈ B ∧ p.val.2.2 ∈ C := by
    obtain ⟨ha,hbc⟩ := Finset.mem_product.mp p.property
    exact ⟨ha,Finset.mem_product.mp hbc⟩
  have neAB {x y} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
    fun h => Finset.disjoint_left.mp hAB hx (h.symm ▸ hy)
  have neAC {x y} (hx : x ∈ A) (hy : y ∈ C) : x ≠ y :=
    fun h => Finset.disjoint_left.mp hAC hx (h.symm ▸ hy)
  have neBC {x y} (hx : x ∈ B) (hy : y ∈ C) : x ≠ y :=
    fun h => Finset.disjoint_left.mp hBC hx (h.symm ▸ hy)
  let f := fun p : {x // x ∈ A.product (B.product C)} =>
    let h := in_blocks p
    distinctCell p.val.1 p.val.2.1 p.val.2.2
      (neAB h.1 h.2.1) (neAC h.1 h.2.2) (neBC h.2.1 h.2.2)
  have eq_cell (p) : (f p).val = {p.val.1,p.val.2.1,p.val.2.2} := rfl
  have hf : Function.Injective f := by
    intro p q h
    have eq := congrArg Subtype.val h
    rw [eq_cell,eq_cell] at eq
    obtain ⟨hpA,hpB,hpC⟩ := in_blocks p
    obtain ⟨hqA,hqB,hqC⟩ := in_blocks q
    have ha : p.val.1 = q.val.1 := by
      have hm : p.val.1 ∈ ({q.val.1,q.val.2.1,q.val.2.2} : Finset (Fin n)) := by
        rw [← eq]
        simp
      simpa [Finset.mem_insert, neAB hpA hqB, neAC hpA hqC] using hm
    have hb : p.val.2.1 = q.val.2.1 := by
      have hm : p.val.2.1 ∈ ({q.val.1,q.val.2.1,q.val.2.2} : Finset (Fin n)) := by
        rw [← eq]
        simp
      simpa [Finset.mem_insert, (neAB hqA hpB).symm, neBC hpB hqC] using hm
    have hc : p.val.2.2 = q.val.2.2 := by
      have hm : p.val.2.2 ∈ ({q.val.1,q.val.2.1,q.val.2.2} : Finset (Fin n)) := by
        rw [← eq]
        simp
      simpa [Finset.mem_insert, (neAC hqA hpC).symm, (neBC hqB hpC).symm] using hm
    exact Subtype.ext (Prod.ext ha (Prod.ext hb hc))
  refine ⟨P.image f, ?_, ?_⟩
  · simpa [P,Finset.card_product,mul_assoc] using Finset.card_image_of_injective P hf
  · intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ha,hb,hc⟩ := in_blocks p
    exact ⟨_,ha,_,hb,_,hc,eq_cell p⟩

end TripletQueries
