module
public import GeodesicSharing.Branches
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {x y z : V} {f : Edge → ℕ} {G H : Network}
  {t u : Hierarchy} {E : Finset Pair}

theorem depth_mono (s : tips t ⊆ tips u) : depth D x u ≤ depth D x t :=
  sum_le_sum_of_subset (common_mono s)

theorem join_bill (D : SplitData) (x : V) (t u : Hierarchy) :
    depth D x (.join t u) + below D x (.join t u) + depth D x (.join t u) =
      depth D x t + below D x t + (depth D x u + below D x u) := by
  let b := depth D x (.join t u)
  have l : b ≤ depth D x t := depth_mono (show tips t ⊆ tips (.join t u) from subset_union_left)
  have r : b ≤ depth D x u := depth_mono (show tips u ⊆ tips (.join t u) from subset_union_right)
  rw [below]
  calc
    _ = (b + (depth D x t - b)) + below D x t + ((b + (depth D x u - b)) + below D x u) := by
      unfold b;ac_rfl
    _ = _ := by rw [add_tsub_cancel_of_le l,add_tsub_cancel_of_le r]

theorem Good.start {v : V} (p : Good G f v y H) (n : H.Nonempty) :
    ∃ e ∈ H, ∃ z, Links e v z := by
  cases p.tr with
  | nil => simp at n
  | step l _ _ => exact ⟨_,mem_insert_self ..,_,l⟩

theorem hierarchy_extract (hx : x ∈ D.X) (g : Positive G) (sep : Separates f G)
    {v : V} {Y : Finset V} {P : V → Network} {a : ℝ≥0} {S : Network}
    (r : Branches D G f x v Y P a) (n : Y.Nonempty) (s : ∀ y ∈ Y, P y ⊆ S) :
    ∃ t, properHierarchy t ∧ tips t = Y ∧ depth D x t + below D x t ≤ a + mass S := by
  by_cases h : ∃ y ∈ Y, (P y).Nonempty
  · obtain ⟨y,m,k⟩ := h
    obtain ⟨e,j,w,l⟩ := (r.good y m).start k
    have i := s y m j
    by_cases p : ∀ z ∈ Y, e ∈ P z
    · have b (z) (k : z ∈ Y) : (P z).erase e ⊆ S.erase e := erase_subset_erase e (s z k)
      obtain ⟨t,d,o,c⟩ := hierarchy_extract hx g sep (r.peel g sep l p) n b
      refine ⟨t,d,o,c.trans_eq ?_⟩
      rw [add_assoc,← mass_insert (notMem_erase e S),insert_erase i]
    push Not at p
    obtain ⟨A,B,m1,m2,i1,i2,e1,d,t⟩ := r.split g sep l ⟨y,m,j⟩ p
    have u : A.biUnion P ∪ B.biUnion P ⊆ S := by
      rw [← union_biUnion,e1]
      exact biUnion_subset_iff_forall_subset.mpr s
    have n1 := card_le_card (subset_union_left.trans u)
    have n2 := card_le_card (subset_union_right.trans u)
    obtain ⟨T,kT,fT,cT⟩ := hierarchy_extract hx g sep (r.sub i1.1) m1
      (fun _ h => subset_biUnion_of_mem P h)
    obtain ⟨U,kU,fU,cU⟩ := hierarchy_extract hx g sep (r.sub i2.1) m2
      (fun _ h => subset_biUnion_of_mem P h)
    have eq : tips (.join T U) = Y := by rw [tips,fT,fU,e1]
    refine ⟨.join T U,⟨by rwa [fT,fU],kT,kU⟩,eq,?_⟩
    apply le_of_add_le_add_right (a := depth D x (.join T U))
    rw [join_bill]
    apply (add_le_add cT cU).trans
    have v := mass_mono u
    rw [mass_union t] at v
    exact (show _ = a + (mass (A.biUnion P) + mass (B.biUnion P)) + a from by ac_rfl).trans_le
      (add_le_add (add_le_add_right v a) (r.bound hx eq))
  push Not at h
  have z (y) (m : y ∈ Y) : P y = ∅ := h y m
  have eq (y) (m : y ∈ Y) : v = y := by
    have t := (r.good y m).tr
    rw [z y m] at t
    exact t.same
  obtain ⟨y,m⟩ := n
  have hy : Y = {y} := by
    ext u
    rw [mem_singleton]
    exact ⟨fun i => (eq u i).symm.trans (eq y m),fun e => e.symm ▸ m⟩
  refine ⟨.tip y,trivial,hy.symm,?_⟩
  have q := r.exactLen _ m
  rw [z y m,mass_empty,add_zero] at q
  rw [depth,tips,below,add_zero,common_single hx (r.inside m),q]
  exact le_self_add
termination_by Y.card + S.card
decreasing_by
  all_goals first
    | exact Nat.add_lt_add_left (card_erase_lt_of_mem i) _
    | exact Nat.add_lt_add_of_lt_of_le (card_lt_card i1) n1
    | exact Nat.add_lt_add_of_lt_of_le (card_lt_card i2) n2

end GeodesicSharing
