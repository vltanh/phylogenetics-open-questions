module
public import BackboneDegree.Factors
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


def interiors (H : Finset (Finset (Fin n))) (s : Finset (Fin n)) :=
  H.filter fun a => 1 < a.card ∧ a ⊆ s

theorem interior_step (hs : s ∈ H) (hn : 1 < s.card) :
    interiors H s = insert s ((children H s).biUnion (interiors H)) := by
  ext a
  constructor
  · intro ha
    obtain ⟨ah,aa,sub⟩ := mem_filter.mp ha
    by_cases he : a = s
    · exact mem_insert.mpr (.inl he)
    obtain ⟨b,hb,ab⟩ := below ah (Finset.ssubset_iff_subset_ne.mpr ⟨sub,he⟩)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨ah,aa,ab⟩⟩)
  intro ha
  rcases mem_insert.mp ha with rfl|ha
  · exact mem_filter.mpr ⟨hs,hn,Subset.refl _⟩
  obtain ⟨b,hb,ab⟩ := mem_biUnion.mp ha
  obtain ⟨ah,aa,ab⟩ := mem_filter.mp ab
  exact mem_filter.mpr ⟨ah,aa,Subset.trans ab (ssubset_def.mp (child_sub hb).2).1⟩

theorem interior_disjoint (h : Parts (children H s)) :
    (↑(children H s) : Set (Finset (Fin n))).PairwiseDisjoint (interiors H) := by
  intro a ha b hb ne
  apply disjoint_left.mpr
  intro t ta tb
  obtain ⟨_,ht,sa⟩ := mem_filter.mp ta
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
  exact disjoint_left.mp (h.separate a ha b hb ne) (sa hx) ((mem_filter.mp tb).2.2 hx)

theorem below_count (hn : 3 ≤ n) (hl : Laminar (backbone C o))
    (ha : ∀ a ∈ backbone C o, Allowed C a) (hs : s ∈ backbone C o) :
    refinements C (backbone C o) s =
      ∏ a ∈ interiors (backbone C o) s, localCount C (backbone C o) a := by
  induction sz : s.card using Nat.strong_induction_on generalizing s with
  | ind d ih =>
    subst d
    by_cases hh : 1 < s.card
    · have parts := child_parts hn hl s
      have hne : (children (backbone C o) s).Nonempty := by
        obtain ⟨x,hx⟩ := base_ne hn hs
        have hm : x ∈ spread (children (backbone C o) s) := (child_union hs hh).symm ▸ hx
        obtain ⟨a,h,_⟩ := mem_biUnion.mp hm
        exact ⟨a,h⟩
      have neq : s ∉ (children (backbone C o) s).biUnion (interiors (backbone C o)) := by
        intro h
        obtain ⟨a,h,sa⟩ := mem_biUnion.mp h
        exact (ssubset_def.mp (child_sub h).2).2 (mem_filter.mp sa).2.2
      have eq := distribute hl hs ha parts (Subset.refl _) hne
      rw [child_union hs hh] at eq
      rw [eq,interior_step hs hh,prod_insert neq,prod_biUnion (interior_disjoint parts)]
      congr 1
      exact prod_congr rfl fun a ha' =>
        ih _ (card_lt_card (child_sub ha').2) (child_sub ha').1 rfl
    obtain ⟨x,hx⟩ := base_ne hn hs
    have heq := eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun a h => card_le_one.mp (Nat.le_of_not_gt hh) a h x hx⟩
    have hem : interiors (backbone C o) s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a hm
      obtain ⟨_,lt,le⟩ := mem_filter.mp hm
      exact hh (lt_of_lt_of_le lt (card_le_card le))
    have pp : refines C (backbone C o) s :=
      ⟨ha _ hs,fun a h => hl a h _ hs⟩
    rw [hem,prod_empty,heq,refinements]
    exact one_count _ (heq ▸ pp)

theorem factor_refinements {n k r : Nat} (hn : 3 ≤ n) (C : Fin k → Fin n → Fin r) (o : Fin n)
    (hL : Laminar (backbone C o)) (hA : ∀ a ∈ backbone C o, Allowed C a) :
    globalCount C o =
      ∏ a ∈ (backbone C o).filter (fun a => 1 < a.card), localCount C (backbone C o) a := by
  have he : interiors (backbone C o) (univ.erase o) =
      (backbone C o).filter (fun a => 1 < a.card) := by
    apply filter_congr
    exact fun a ha => and_iff_left (sub_away ha)
  rw [global_refines,← he]
  exact below_count hn hL hA (away_mem C o)

end BackboneDegree
