module
public import CherryDeficit.Color
@[expose] public noncomputable section
namespace CherryDeficit
open List

variable {α : Type} {x y : ℕ} {o : List ℕ}

theorem ord_from_pair (s : [x,y] <+ o) (once : o.count y ≤ 1) :
    o.idxOf x < o.idxOf y := by
  induction o with
  | nil => simp at s
  | cons v l ih =>
    by_cases e : y = v
    · subst v
      rcases sublist_cons_iff.mp s with sub|⟨u,h,t⟩
      · have := count_pos_iff.mpr (sub.subset (show y ∈ [x,y] by simp))
        simp at once; omega
      have f := (List.cons.inj h).2
      subst u
      have := count_pos_iff.mpr (t.subset (mem_singleton_self _))
      simp at once; omega
    by_cases g : x = v
    · subst v; simp [Ne.symm e]
    have sub := (sublist_cons_iff.mp s).resolve_right (by simp [g])
    have a := ih sub ((count_le_count_cons ..).trans once)
    simp [Ne.symm e,Ne.symm g,a]

theorem pair_from_ord [DecidableEq α] {x y : α} {l : List α}
    (p : l.idxOf x < l.idxOf y) (hy : y ∈ l) : [x,y] <+ l := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    have e : y ≠ a := by rintro rfl; simp at p
    have m := (mem_cons.mp hy).resolve_left e
    by_cases g : x = a
    · subst a; exact Sublist.cons_cons _ (singleton_sublist.mpr m)
    exact (ih (by simpa [idxOf_cons,e,g,Ne.symm e,Ne.symm g] using p) m).cons _

def byScore (s : List α) (f : α → ℤ) := s.mergeSort (fun i j => decide (f i ≤ f j))

theorem byScore_perm (s : List α) (f : α → ℤ) : (byScore s f).Perm s :=
  mergeSort_perm _ _

theorem index_order {l : List α} [DecidableEq α] {f : α → ℤ}
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (lt : f a < f b) :
    [a,b] <+ byScore l f := by
  have h : (byScore l f).Pairwise fun i j => f i ≤ f j := by
    unfold byScore
    simpa using pairwise_mergeSort (le:=fun i j => decide (f i ≤ f j))
      (by simp; exact fun _ _ _ => le_trans) (by simp; exact fun _ _ => le_total ..) l
  have a' : a ∈ byScore l f := (byScore_perm l f).mem_iff.mpr ha
  have b' : b ∈ byScore l f := (byScore_perm l f).mem_iff.mpr hb
  refine pair_from_ord ?_ b'
  by_contra! le
  rcases le.eq_or_lt with eq|lt'
  · exact lt.ne (congrArg f ((idxOf_inj b').mp eq).symm)
  have k := pairwise_iff_getElem.mp h _ _ (idxOf_lt_length_iff.mpr b')
    (idxOf_lt_length_iff.mpr a') lt'
  rw [getElem_idxOf,getElem_idxOf] at k
  exact lt.not_ge k

theorem valid_mem {D : Diagram} {X : Finset ℕ} (h : Valid X D) {a} : a ∈ D.order ↔ a ∈ X := by
  rw [←h.2.1,mem_toFinset]

theorem budget {D : Diagram} {X : Finset ℕ} (h : Valid X D) {a} (ha : a ∈ X) :
    ∑ z ∈ X, (D.slots z).count a ≤ 2 := by rw [h.2.2.2 _ ha]; split <;> omega

theorem two_donors {D : Diagram} {X : Finset ℕ} (h : Valid X D)
    {a b v} (ha : a ∈ X) (hb : b ∈ X) (ne : b ≠ a) (p : v ∈ D.slots b) :
    (D.slots a).count v ≤ 1 := by
  have z := Finset.sum_le_sum_of_subset (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr ha))
    (f:=fun i => (D.slots i).count v)
  rw [Finset.sum_insert (by simpa using ne),Finset.sum_singleton] at z
  have := budget h (h.2.2.1 b hb _ p).1
  have := count_pos_iff.mpr p
  omega

end CherryDeficit
