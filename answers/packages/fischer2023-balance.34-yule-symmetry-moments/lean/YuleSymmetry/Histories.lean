module

public import YuleSymmetry.Defs
import all YuleSymmetry.Defs

public section
namespace YuleSymmetry

theorem Shape.size_pos (t : Shape) : 0 < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simpa [Shape.size] using Nat.add_pos_left hl r.size

theorem Shape.join_size (l r : Shape) : (l.join r).size = l.size + r.size := by
  unfold Shape.join
  split <;> simp [Shape.size, Nat.add_comm]

theorem Shape.sym_lt_size (t : Shape) : t.sym < t.size := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
      simp only [Shape.sym, Shape.size]
      split <;> omega

theorem Shape.grow_length (t : Shape) : t.grow.length = t.size := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp [Shape.grow, Shape.size, hl, hr]

theorem Shape.grow_size {t u : Shape} (h : u ∈ t.grow) : u.size = t.size + 1 := by
  induction t generalizing u with
  | leaf =>
      simp [Shape.grow] at h
      subst u
      rfl
  | fork l r hl hr =>
      simp only [Shape.grow, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [Shape.join_size, hl hv, Shape.size]
        omega
      · rw [Shape.join_size, hr hv, Shape.size]
        omega

theorem histories_size {n : ℕ} {s : Shape} (h : s ∈ histories n) : s.size = n := by
  induction n generalizing s with
  | zero => simp [histories] at h
  | succ n ih =>
      cases n with
      | zero =>
          simp [histories] at h
          subst s
          rfl
      | succ n =>
          simp only [histories, Nat.succ_ne_zero, if_false, List.mem_flatMap] at h
          obtain ⟨t, ht, hs⟩ := h
          rw [Shape.grow_size hs, ih ht]

private theorem history_flatMap_length (n : ℕ) (ts : List Shape)
    (hsize : ∀ t ∈ ts, t.size = n) :
    (ts.flatMap Shape.grow).length = ts.length * n := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      simp only [List.flatMap_cons, List.length_append, Shape.grow_length, List.length_cons]
      rw [hsize t (by simp), ih (fun u hu => hsize u (by simp [hu])), Nat.add_mul]
      omega

theorem total_histories (n : ℕ) (hn : 0 < n) : (histories n).length = (n-1).factorial := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ n =>
          rw [histories]
          simp only [Nat.succ_ne_zero, if_false]
          rw [history_flatMap_length (n+1) _ (fun _ h => histories_size h),
            ih (by omega)]
          simp [Nat.factorial_succ, Nat.mul_comm]


theorem Shape.join_mem_shapes {l r : Shape}
    (hl : l ∈ shapes l.size) (hr : r ∈ shapes r.size) :
    l.join r ∈ shapes (l.size + r.size) := by
  have hL := l.size_pos
  have hR := r.size_pos
  let m := l.size + r.size - 2
  have hm : l.size + r.size = m + 2 := by dsimp [m]; omega
  let i : Fin (m+1) := ⟨l.size - 1, by omega⟩
  have hi : i.val + 1 = l.size := by dsimp [i]; omega
  have hj : m+1-i.val = r.size := by dsimp [i]; omega
  rw [hm, shapes]
  apply Finset.mem_biUnion.2
  refine ⟨i, Finset.mem_univ _, Finset.mem_image.2 ?_⟩
  refine ⟨(l,r), Finset.mem_product.2 ?_, rfl⟩
  change l ∈ shapes (i.val + 1) ∧ r ∈ shapes (m + 1 - i.val)
  rw [hi, hj]
  exact ⟨hl, hr⟩

theorem Shape.size_of_mem_shapes (j : ℕ) (t : Shape) (ht : t ∈ shapes j) : t.size = j := by
  revert t
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      intro t ht
      cases j with
      | zero => simp [shapes] at ht
      | succ j =>
          cases j with
          | zero =>
              simp [shapes] at ht
              simp [ht, Shape.size]
          | succ j =>
              rw [shapes] at ht
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 ht
              obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.1 hi
              have hab := Finset.mem_product.1 hp
              have hia := i.isLt
              rw [Shape.join_size, ih (i.val+1) (by omega) _ hab.1,
                ih (j+1-i.val) (by omega) _ hab.2]
              omega

theorem Shape.grow_mem_shapes {t u : Shape} (ht : t ∈ shapes t.size)
    (hu : u ∈ t.grow) : u ∈ shapes u.size := by
  induction t generalizing u with
  | leaf =>
      simp [Shape.grow] at hu
      subst u
      have hleaf : Shape.leaf ∈ shapes Shape.leaf.size := by simp [Shape.size, shapes]
      simpa [Shape.join, Shape.code, Shape.size] using Shape.join_mem_shapes hleaf hleaf
  | fork l r hl hr =>
      have hL := l.size_pos
      have hR := r.size_pos
      simp only [Shape.size] at ht
      let m := l.size + r.size - 2
      have hm : l.size + r.size = m + 2 := by dsimp [m]; omega
      rw [hm, shapes] at ht
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 ht
      obtain ⟨⟨a,b⟩, hab, heq⟩ := Finset.mem_image.1 hi
      have hpair := Finset.mem_product.1 hab
      change a ∈ shapes (i.val + 1) ∧ b ∈ shapes (m + 1 - i.val) at hpair
      have ha : a ∈ shapes a.size := by
        rw [Shape.size_of_mem_shapes _ _ hpair.1]
        exact hpair.1
      have hb : b ∈ shapes b.size := by
        rw [Shape.size_of_mem_shapes _ _ hpair.2]
        exact hpair.2
      change a.join b = .fork l r at heq
      have hchildren : l ∈ shapes l.size ∧ r ∈ shapes r.size := by
        unfold Shape.join at heq
        split at heq
        · injection heq with e₁ e₂
          exact ⟨e₁ ▸ ha, e₂ ▸ hb⟩
        · injection heq with e₁ e₂
          exact ⟨e₁ ▸ hb, e₂ ▸ ha⟩
      simp only [Shape.grow, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · rw [Shape.join_size]
        exact Shape.join_mem_shapes (hl hchildren.1 hv) hchildren.2
      · rw [Shape.join_size]
        exact Shape.join_mem_shapes hchildren.1 (hr hchildren.2 hv)

theorem histories_mem_shapes {n : ℕ} {t : Shape} (h : t ∈ histories n) :
    t ∈ shapes n := by
  rw [← histories_size h]
  induction n generalizing t with
  | zero => simp [histories] at h
  | succ n ih =>
      cases n with
      | zero =>
          simp [histories] at h
          subst t
          simp [Shape.size, shapes]
      | succ n =>
          simp only [histories, Nat.succ_ne_zero, if_false, List.mem_flatMap] at h
          obtain ⟨s, hs, ht⟩ := h
          exact Shape.grow_mem_shapes (ih hs) ht

end YuleSymmetry
