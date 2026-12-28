module

public import BiconvexInput.CoverDefs

@[expose] public section
namespace BiconvexInput
open Finset

theorem first_available {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (s : Finset (Fin m))
    (f : Fin m → ℕ) (x : Fin m) :
    ∃ k, (available l r s f x k ∨ k = n) ∧
      ∀ j, available l r s f x j → k ≤ j := by
  classical
  by_cases h : ∃ j, available l r s f x j
  · exact ⟨Nat.find h,Or.inl (Nat.find_spec h),fun _ t => Nat.find_min' h t⟩
  · exact ⟨n,Or.inr rfl,fun j t => False.elim (h ⟨j,t⟩)⟩

theorem greedy_step {m n : ℕ} (l r : Fin m → ℕ) (s : Finset (Fin m))
    (f : Fin m → ℕ) (x : Fin m) (k : ℕ) (hx : x ∉ s)
    (last : ∀ y ∈ s, r y ≤ r x) (old : schedule n l r s f)
    (choice : available l r s f x k ∨ k = n)
    (least : ∀ j, available l r s f x j → k ≤ j) :
    schedule n l r (insert x s) (Function.update f x k) := by
  let g := Function.update f x k
  have gx : g x = k := Function.update_self x k f
  have gy (y) (hy : y ∈ s) : g y = f y :=
    Function.update_of_ne (by rintro rfl; exact hx hy) k f
  have diff (y) (hy : y ∈ s) (h : k < n) : f y ≠ k :=
    (choice.resolve_right h.ne).2.2 y hy
  change schedule n l r (insert x s) g
  refine ⟨?_,?_,?_⟩
  · intro y h
    rcases mem_insert.mp h with rfl|mem
    · rw [gx]
      exact choice.imp_left (fun t => ⟨t.1,t.2.1⟩)
    · rw [gy y mem]
      exact old.1 y mem
  · intro y hy z hz small eq
    rcases mem_insert.mp hy with rfl|a <;> rcases mem_insert.mp hz with rfl|b
    · rfl
    · rw [gx] at small eq
      exact False.elim (diff _ b small ((gy _ b).symm.trans eq.symm))
    · rw [eq,gx] at small
      exact False.elim (diff _ a small ((gy _ a).symm.trans (eq.trans gx)))
    · rw [gy y a] at small eq
      rw [gy z b] at eq
      exact old.2.1 y a z b small eq
  · intro y hy j lo hi sm
    rcases mem_insert.mp hy with eq|a
    · subst y
      rw [gx] at sm
      have blocked : ∃ z ∈ s, f z = j := by
        by_contra! h
        exact sm.not_ge (least j ⟨lo,hi,h⟩)
      obtain ⟨z,hz,e⟩ := blocked
      exact ⟨z,mem_insert_of_mem hz,(gy z hz).trans e,last z hz⟩
    · rw [gy y a] at sm
      obtain ⟨z,hz,e,p⟩ := old.2.2 y a j lo hi sm
      exact ⟨z,mem_insert_of_mem hz,(gy z hz).trans e,p⟩

theorem greedy_schedule {m : ℕ} (n : ℕ) (l r : Fin m → ℕ) (s : Finset (Fin m)) :
    ∃ f, schedule n l r s f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x,hx,hr⟩ := Finset.exists_max_image _ r h
      obtain ⟨f,old⟩ := ih _ (erase_ssubset hx)
      obtain ⟨k,choice,least⟩ := first_available n l r (s.erase x) f x
      refine ⟨Function.update f x k,?_⟩
      have next := greedy_step l r (s.erase x) f x k (notMem_erase _ _)
        (fun y hy => hr y (mem_of_mem_erase hy)) old choice least
      rw [insert_erase hx] at next
      exact next
    · refine ⟨fun _ => n,?_⟩
      simp [schedule,not_nonempty_iff_eq_empty.mp h]

end BiconvexInput
