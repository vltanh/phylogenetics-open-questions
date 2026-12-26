module

public import InversionMoments.SparseSigns

open scoped Classical

public section

namespace InversionMoments

open Finset

variable {n L : ℕ} {X Y : Order n}

private theorem read_pos (s : ℕ) (b : Bool) (X : Order n) (i : Fin n) :
    (reading s b X i).1 =
      (if b then -(X i).1 else (X i).1) + (⟨s%n,Nat.mod_lt _ i.pos⟩ : Fin n) := by
  apply Fin.ext
  cases b <;> simp [reading,turn,flipOrder,Fin.val_add,Fin.neg_def]

private theorem read_close (s : ℕ) (b : Bool) (X : Order n) (i j : Fin n)
    (h : near L (reading s b X i).1 (reading s b X j).1) :
    near L (X i).1 (X j).1 := by
  let : NeZero n := ⟨i.pos.ne'⟩
  rw [read_pos,read_pos] at h
  cases b
  · simpa [near] using h
  simp only [ite_true,add_sub_add_right_eq_sub,near,neg_sub_neg] at h
  exact h.symm

private theorem read_order (s : ℕ) (b : Bool) (v : isOrder X) :
    isOrder (reading s b X) := by
  apply (Finite.injective_iff_bijective).mp
  intro i j h
  let : NeZero n := ⟨i.pos.ne'⟩
  change (reading _ _ _ _).1 = (reading _ _ _ _).1 at h
  rw [read_pos,read_pos] at h
  cases b <;> exact v.1 (by simpa using h)

private theorem count_changed (X : Order n) (v : isOrder X) (h : History n L) :
    (univ.filter fun i => (applyHistory X h i).2 ≠ (X i).2).card ≤ h.length * L := by
  let touched (e : Fin n × Fin L) := univ.filter fun i => ((X i).1-e.1).val < L
  have le (e : Fin n × Fin L) : (touched e).card ≤ L := by
    have r : (touched e).card ≤ (range L).card := by
      apply card_le_card_of_injOn fun i => ((X i).1-e.1).val
      · exact fun i p => mem_range.mpr (mem_filter.mp p).2
      intro i _ j _ a
      let : NeZero n := ⟨i.pos.ne'⟩
      exact v.1 (sub_left_inj.mp (Fin.ext a))
    simpa using r
  calc
    _ ≤ (h.toFinset.biUnion touched).card := by
      apply card_le_card
      intro i p
      obtain ⟨e,u,a⟩ := first_touch X i h (mem_filter.mp p).2
      exact mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr u,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    _ ≤ ∑ e ∈ h.toFinset, (touched e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ h.toFinset, L := sum_le_sum fun e _ => le e
    _ ≤ _ := by simpa using Nat.mul_le_mul_right L h.toFinset_card_le

private theorem opposite (h g : History n L)
    (s t : ℕ) (b c : Bool) (v : isOrder X) (p : b ≠ c)
    (r : applyHistory (reading s b X) g = reading t c (applyHistory X h)) :
    n ≤ h.length * L + g.length * L := by
  let A := univ.filter fun i => (applyHistory X h i).2 ≠ (X i).2
  let B := univ.filter fun i => (applyHistory (reading s b X) g i).2 ≠ (reading s b X i).2
  have sub : (univ : Finset (Fin n)) ⊆ A ∪ B := by
    intro i _
    apply mem_union.mpr
    by_cases w : (applyHistory X h i).2 = (X i).2
    · right
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [r]
      cases b <;> cases c <;> simp [reading,turn,flipOrder,w] at p ⊢
    left
    exact mem_filter.mpr ⟨mem_univ _,w⟩
  have q := (card_le_card sub).trans ((card_union_le A B).trans
    (Nat.add_le_add (count_changed _ v h) (count_changed _ (read_order s b v) g)))
  simpa using q

private theorem same (hl : L ≤ n) (h g : History n L) (s t : ℕ) (b : Bool)
    (v : isOrder X) (r : applyHistory (reading s b X) g = reading t b (applyHistory X h)) :
    h.length ≤ g.length + (crowded L (starts h)).card := by
  choose w hw using fun i => v.2 (starts h i)
  change ∀ i, (X (w i)).1 = starts h i at hw
  let S := univ \ crowded L (starts h)
  have clean {i : Fin h.length} (hi : i ∈ S) :
      ∀ j, i ≠ j → ¬near L (starts h i) (starts h j) := by
    intro j p q
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,j,p,q⟩)
  have covered (i : S) : ∃ e ∈ g, ((reading s b X (w i)).1-e.1).val < L := by
    apply first_touch
    have q := isolated_sign hl X (w i) h i (hw i) (clean i.2)
    rw [r]
    cases b <;> simpa [reading,turn,flipOrder]
  choose f hf using covered
  have le : (univ : Finset S).card ≤ g.toFinset.card := by
    refine card_le_card_of_injOn f (fun i _ => List.mem_toFinset.mpr (hf i).1) ?_
    intro i _ j _ eq
    have a := (hf i).2
    rw [eq] at a
    have k := read_close _ _ _ _ _ (common_start a (hf j).2)
    rw [hw,hw] at k
    exact Subtype.ext (by_contra fun u => clean i.2 j u k)
  have z : h.length - (crowded L (starts h)).card ≤ g.length := by
    simpa [S,card_sdiff_of_subset] using le.trans g.toFinset_card_le
  omega

theorem isolated_lower (n L : ℕ) (hp : 0 < L) (hl : L ≤ n) (X : Order n)
    (v : isOrder X) (h g : History n L) (hs : 2 * (h.length * L) ≤ n)
    (r : joins X (applyHistory X h) g) :
    h.length ≤ g.length + (crowded L (starts h)).card := by
  obtain ⟨s,t,b,c,q⟩ := r
  by_cases p : b=c
  · subst c
    exact same hl h g s t b v q
  have z := opposite h g s t b c v p q
  have k : h.length ≤ g.length := le_of_mul_le_mul_right (by omega : h.length*L ≤ g.length*L) hp
  omega

end InversionMoments
