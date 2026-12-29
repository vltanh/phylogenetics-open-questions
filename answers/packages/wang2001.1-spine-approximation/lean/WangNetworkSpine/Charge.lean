module

public import WangNetworkSpine.Visible

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}

variable {N : Network n m} {v w : Fin N.size}
  {J : Labels n} {T : Finset (Sites m)}


variable {f : Fin n → Fin N.size}


lemma before_max (h : Represents N M J T f) (c : demand M J T x)
    (e : ∀ i ∈ J, f i ≤ v) : ∃ w < v, x ∈ N.state w := by
  obtain ⟨i,g,j,r,p,q,u⟩ := h.two c
  rcases lt_or_eq_of_le (e i g) with t|t
  · exact ⟨_,t,p⟩
  · exact ⟨_,lt_of_le_of_ne (e j r) (fun y => u (t.trans y.symm)),q⟩

def expense (N : Network n m) (k : ℕ) :=
  ((retics N).filter (fun i => i.val < k)).card

lemma expense_le (N : Network n m) (k : ℕ) : expense N k ≤ expense N (k+1) :=
  card_le_card (fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,Nat.lt_succ_of_lt (mem_filter.mp t).2⟩)

lemma expense_add (v : Fin N.size) (e : (N.parents v).card = 2) :
    expense N (v.val+1) = expense N v.val + 1 := by
  have eq : ((retics N).filter (fun i => i.val < v.val+1)) =
      insert v ((retics N).filter (fun i => i.val < v.val)) := by
    ext p
    simp only [mem_filter,mem_insert]
    by_cases d : p = v
    · subst p; simp [retics,e]
    · have a : p.val ≠ v.val := mt Fin.ext d
      simp [d,show p.val < v.val+1 ↔ p.val < v.val from by omega]
  unfold expense
  rw [eq,card_insert_of_notMem (by simp)]

lemma expense_end (N : Network n m) : expense N N.size = cost N := by
  unfold expense
  rw [filter_eq_self.mpr (fun v _ => v.isLt)]
  rfl

lemma retreat (hw : Realizes N M) (h : Represents N M J T f)
    (u : (N.parents v).card = 1) (p : w ∈ N.parents v) (e : ∀ i ∈ J, f i ≤ v) :
    Represents N M J T (fun i => if f i = v then w else f i) := by
  intro i k x g
  rw [← h i k x g]
  simp only
  split
  · rename_i z
    rw [z]
    refine ⟨fun a => no_loss hw u p a,fun a => ?_⟩
    by_contra y
    obtain ⟨q,t,j⟩ := before_max h g e
    obtain ⟨r,d,l⟩ := gain_earlier hw j
    exact (d.trans_lt t).ne (gain_uniq hw l (show gains N v x from ⟨u,a,w,p,y⟩))
  · rfl

lemma slice_bound (hw : Realizes N M) (k : ℕ) (e : ∀ i ∈ J, (f i).val < k)
    (h : Represents N M J T f) (s : separated M T) (w : ∀ C ∈ T, visible M J C) :
    T.card ≤ expense N k := by
  induction k generalizing J f T with
  | zero =>
    have a : T = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro C c
      obtain ⟨x,_,y,_,⟨i,j,_⟩,_⟩ := w _ c
      exact Nat.not_lt_zero _ (e _ j)
    simp [a]
  | succ k ih =>
    by_cases m : ∃ i ∈ J, (f i).val = k
    · obtain ⟨i,j,rfl⟩ := m
      have p : ∀ a ∈ J, f a ≤ f i := fun a l => Nat.le_of_lt_succ (e a l)
      by_cases r : f i = N.root
      · have a : T = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          intro C c
          obtain ⟨x,hx,y,hy,g⟩ := w _ c
          obtain ⟨v,t,_⟩ := before_max h ⟨C,c,hx,y,hy,g⟩ p
          rw [r] at t
          exact Nat.not_lt_zero _ ((show v.val < N.root.val from t).trans_le hw.1.le)
        simp [a]
      rcases hw.2.2.2.1 _ r with g|g
      · obtain ⟨q,t⟩ := card_pos.mp (by omega : 0 < (N.parents (f i)).card)
        apply le_trans _ (expense_le N _)
        refine ih ?_ (retreat hw h g t p) s w
        intro a l
        split
        · exact earlier hw t
        · exact show f a < f i from lt_of_le_of_ne (p _ l) (by assumption)
      · let J' := without J f (f i)
        let T' := T.filter (visible M J')
        have l : T' ⊆ T := filter_subset _ _
        have u : J' ⊆ J := filter_subset _ _
        rw [expense_add _ g]
        apply (loss_bound h s w _).trans
        refine Nat.add_le_add_right (ih ?_ (represents_restrict h u l) (s.sub l)
          (fun _ t => (mem_filter.mp t).2)) _
        intro a d
        exact show f a < f i from lt_of_le_of_ne (p _ (u d)) (mem_filter.mp d).2
    · have j : ∀ i ∈ J, (f i).val < k := fun i a =>
        lt_of_le_of_ne (Nat.le_of_lt_succ (e i a)) (fun u => m ⟨i,a,u⟩)
      exact (ih j h s w).trans (expense_le N k)

lemma separate_parts (hp : ConflictPartition M parts) : separated M (nontrivial parts) := by
  intro C c D d e
  rcases le_total (priority M C) (priority M D) with l|l
  · exact .inl (below_union hp (nontriv_iff.mp c).1 (nontriv_iff.mp d).1 e l)
  · exact .inr (below_union hp (nontriv_iff.mp d).1 (nontriv_iff.mp c).1 e.symm l)

/-- `thm:pack` A separated packing of witnessed conflicts spends distinct recombinations. -/
theorem Proof.separated_lower {n m : ℕ} (M : Matrix n m) (T : Finset (Sites m))
    (hsep : separated M T) (hv : ∀ C ∈ T, visible M univ C)
    (N : Network n m) (h : Realizes N M) : T.card ≤ cost N := by
  rw [← expense_end N]
  exact slice_bound h N.size (f := N.leaf) (J := univ) (fun i _ => (N.leaf i).isLt)
    (fun i _ _ _ => by rw [input_state h]) hsep hv

/-- `thm:charge` Each nontrivial component contributes one conflict to a separated packing. -/
theorem Proof.published_conflict_component_lower {n m : ℕ} (M : Matrix n m)
    (_hnorm : Nonredundant M) (parts : Finset (Sites m)) (hp : ConflictPartition M parts)
    (N : Network n m) (h : Realizes N M) :
    (nontrivial parts).card ≤ cost N := by
  exact Proof.separated_lower M _ (separate_parts hp) (fun _ c => visible_univ hp c) N h

end
end WangNetworkSpineChallenge
