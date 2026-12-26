module

public import InversionMoments.SparseDefs

open scoped Classical

public section

namespace InversionMoments

open Finset

variable {n L : ℕ}

theorem close_of_small {a b : Fin n} (u : a.val < L) (v : b.val < L) :
    near L a b := by
  rcases le_total b a with p | p
  · left
    rw [Fin.sub_val_of_le p]
    omega
  right
  rw [Fin.sub_val_of_le p]
  omega

theorem common_start {p q s : Fin n} (u : (p-s).val < L) (v : (q-s).val < L) :
    near L p q := by
  let : NeZero n := ⟨p.pos.ne'⟩
  simpa only [near,sub_sub_sub_cancel_right] using close_of_small u v

theorem common_position {p s t : Fin n} (u : (p-s).val < L) (v : (p-t).val < L) :
    near L s t := by
  let : NeZero n := ⟨p.pos.ne'⟩
  simpa only [near,sub_sub_sub_cancel_left] using close_of_small v u

private theorem offset_sub (p s : Fin n) : offset n p s = (p-s).val := by
  rw [offset,Fin.val_sub,show p.val + n - s.val = n - s.val + p.val by omega]

private theorem untouched_step (X : Order n) (g : Fin n) (e : Fin n × Fin L)
    (no : ¬ ((X g).1 - e.1).val < L) :
    invert e.1 (e.2.val+1) X g = X g := by
  have k : ¬ offset n (X g).1 e.1 < e.2.val + 1 := by rw [offset_sub]; omega
  apply Prod.ext
  · exact Fin.ext (by simp [invert,action,invertPosition,k])
  simp [invert,invertSign,k]

private theorem untouched (X : Order n) (g : Fin n) (h : History n L)
    (no : ∀ e ∈ h, ¬ ((X g).1 - e.1).val < L) :
    applyHistory X h g = X g := by
  induction h generalizing X with
  | nil => rfl
  | cons e t ih =>
    have eq := untouched_step X g e (no e (by simp))
    change applyHistory (invert _ _ X) t g = _
    exact (ih _ (by
      intro a ha
      rw [eq]
      exact no a (List.mem_cons_of_mem _ ha))).trans eq

theorem first_touch (X : Order n) (g : Fin n) (h : History n L)
    (d : (applyHistory X h g).2 ≠ (X g).2) :
    ∃ e ∈ h, ((X g).1-e.1).val < L := by
  by_contra! no
  exact d (congrArg Prod.snd (untouched X g h fun e u => not_lt.mpr (no e u)))

private theorem at_start (hl : L ≤ n) (X : Order n) (g : Fin n) (e : Fin n × Fin L)
    (hs : (X g).1 = e.1) :
    ((invert e.1 (e.2.val+1) X g).1-e.1).val < L ∧
    (invert e.1 (e.2.val+1) X g).2 = !(X g).2 := by
  let : NeZero n := ⟨g.pos.ne'⟩
  have p : offset n (X g).1 e.1 = 0 := by rw [offset_sub,hs,sub_self]; rfl
  have q : (invert e.1 (e.2.val+1) X g).1 = e.1 + (⟨e.2.val,by omega⟩ : Fin n) := by
    apply Fin.ext
    simp [invert,action,invertPosition,p,Fin.val_add]
  rw [q,add_sub_cancel_left]
  exact ⟨e.2.isLt,by simp [invert,invertSign,p]⟩

theorem isolated_sign (hl : L ≤ n) (X : Order n) (g : Fin n) (h : History n L)
    (i : Fin h.length) (hs : (X g).1 = starts h i)
    (hi : ∀ j, i ≠ j → ¬ near L (starts h i) (starts h j)) :
    (applyHistory X h g).2 ≠ (X g).2 := by
  induction h generalizing X with
  | nil => exact Fin.elim0 i
  | cons e t ih =>
    rcases i with ⟨_ | j,u⟩
    · have p := at_start hl X g e hs
      have q : applyHistory (invert e.1 (e.2.val+1) X) t g = invert e.1 (e.2.val+1) X g := by
        apply untouched
        intro a ha hq
        obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
        exact hi ⟨k.val+1,by simp⟩ (by simp) (common_position p.1 hq)
      change (applyHistory (invert e.1 (e.2.val+1) X) t g).2 ≠ _
      rw [q,p.2]
      simp
    have no : ¬((X g).1-e.1).val < L := by
      rw [hs]
      exact fun a => hi 0 (by simp) (Or.inl a)
    have p := untouched_step X g e no
    change (applyHistory (invert e.1 (e.2.val+1) X) t g).2 ≠ _
    rw [← congrArg Prod.snd p]
    apply ih _ ⟨j,by simpa using u⟩ (by rw [p]; exact hs)
    intro k hq
    exact hi ⟨k.val+1,by simp⟩ (by simp; simpa [Fin.ext_iff] using hq)

end InversionMoments
