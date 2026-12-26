module
public import BackboneDegree.Completion
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


theorem parent_shares {i : Fin r} (he : u ∪ v = s) (h : i ∈ crosses c s) :
    i ∈ crosses c u ∨ i ∈ crosses c v := by
  obtain ⟨x,hx,y,hy,e,f⟩ := mem_cross.mp h
  rw [← he,mem_union] at hx
  rw [← he,mem_union,not_or] at hy
  rcases hx with h|h
  · exact .inl (mem_cross.mpr ⟨x,h,y,hy.1,e,f⟩)
  exact .inr (mem_cross.mpr ⟨x,h,y,hy.2,e,f⟩)

theorem pair_test {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s u v : Finset (Fin n))
    (hd : Disjoint u v) (he : u ∪ v = s) (hs : Allowed C s) (hu : Allowed C u) :
    Allowed C v ↔ ∀ j, ((crosses (C j) s) ∪ (crosses (C j) u)).card ≤ 1 := by
  constructor
  · intro hv j
    apply card_le_one.mpr
    have eq (a b) (ha : a ∈ crosses (C j) s) (hb : b ∈ crosses (C j) u) : a = b := by
      rcases parent_shares he ha with h|h
      · exact card_le_one.mp (hu j) a h b hb
      rcases shares hd he hb with h'|h'
      · exact card_le_one.mp (hs j) a ha b h'
      exact card_le_one.mp (hv j) a h b h'
    intro a ha b hb
    rcases mem_union.mp ha with h|h <;> rcases mem_union.mp hb with h'|h'
    · exact card_le_one.mp (hs j) a h b h'
    · exact eq a b h h'
    · exact (eq b a h' h).symm
    exact card_le_one.mp (hu j) a h b h'
  intro h j
  exact (card_le_card (show crosses (C j) v ⊆ crosses (C j) s ∪ crosses (C j) u from
    fun _ hx => mem_union.mpr (shares hd.symm ((union_comm _ _).trans he) hx))).trans (h j)

theorem residual_vector {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s u v : Finset (Fin n))
    (hd : Disjoint u v) (he : u ∪ v = s) (hs : Allowed C s) (hu : Allowed C u)
    (hn : ¬indexed C v) (j : Fin k) :
    crosses (C j) v = crosses (C j) s ∪ crosses (C j) u := by
  have e := (union_comm _ _).trans he
  obtain ⟨a,b⟩ := center hd.symm e hs hu hn
  exact Subset.antisymm (fun _ h => mem_union.mpr (shares hd.symm e h)) (union_subset (a j) (b j))

end BackboneDegree
