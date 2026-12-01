import ReticulateDP.Bounds

namespace ReticulateDP
noncomputable section

variable {V S : Type*} [DecidableEq V]

def bucketSizes : List V → List (Factor V S) → List ℕ
  | [], _ => []
  | x :: xs, fs => (bucketScope x fs).card :: bucketSizes xs (eliminate x fs)

theorem run_append (xs ys : List V) (fs : List (Factor V S)) :
    run (xs ++ ys) fs = run ys (run xs fs) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih => simpa [run] using ih (eliminate x fs)

theorem bucket_sizes_append (xs ys : List V) (fs : List (Factor V S)) :
    bucketSizes (xs ++ ys) fs = bucketSizes xs fs ++ bucketSizes ys (run xs fs) := by
  induction xs generalizing fs with
  | nil => rfl
  | cons x xs ih => simpa [run, bucketSizes] using congrArg
      (List.cons (bucketScope x fs).card) (ih (eliminate x fs))

theorem boundary_bucket_bound (R : Finset V) (x : V) (fs : List (Factor V S))
    (hx : x ∈ R) (hf : ∀ f ∈ fs, f.scope ⊆ R) : (bucketScope x fs).card ≤ R.card := by
  apply Finset.card_le_card
  intro v hv
  rcases Finset.mem_insert.1 hv with h | h
  · simpa [h] using hx
  · obtain ⟨f, hfb, hfv⟩ := (mem_unionScope v _).1 h
    exact hf f (List.mem_filter.1 hfb).1 hfv

theorem boundary_eliminate (R : Finset V) (x : V) (fs : List (Factor V S))
    (hf : ∀ f ∈ fs, f.scope ⊆ R) : ∀ f ∈ eliminate x fs, f.scope ⊆ R := by
  intro f hff v hv
  have h := (scope_eliminate x v fs ((mem_unionScope v _).2 ⟨f, hff, hv⟩)).1
  obtain ⟨g, hg, hgv⟩ := (mem_unionScope v _).1 h
  exact hf g hg hgv

theorem boundary_schedule_bound (R : Finset V) (xs : List V) (fs : List (Factor V S))
    (hx : ∀ x ∈ xs, x ∈ R) (hf : ∀ f ∈ fs, f.scope ⊆ R) :
    ∀ b ∈ bucketSizes xs fs, b ≤ R.card := by
  induction xs generalizing fs with
  | nil => simp [bucketSizes]
  | cons x xs ih =>
    intro b hb
    rcases List.mem_cons.1 hb with h | h
    · subst b
      exact boundary_bucket_bound R x fs (hx x (by simp)) hf
    · exact ih (eliminate x fs) (fun y hy => hx y (by simp [hy]))
        (boundary_eliminate R x fs hf) b h

def nonReticOrder {n : ℕ} (R : Finset (Fin n)) : (k : ℕ) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k+1, hk =>
    let x : Fin n := ⟨k, by omega⟩
    if x ∈ R then nonReticOrder R k (by omega)
    else x :: nonReticOrder R k (by omega)

theorem nonretic_order_run {n : ℕ} (R : Finset (Fin n)) (k : ℕ) (hk : k ≤ n)
    (fs : List (Factor (Fin n) S)) :
    run (nonReticOrder R k hk) fs = runNonretic R k hk fs := by
  induction k generalizing fs with
  | zero => rfl
  | succ k ih =>
    let x : Fin n := ⟨k, by omega⟩
    by_cases h : x ∈ R
    · simpa [nonReticOrder, runNonretic, x, h] using ih (by omega) fs
    · simpa [nonReticOrder, runNonretic, run, x, h] using ih (by omega) (eliminate x fs)

theorem nonretic_order_buckets {n : ℕ} (R : Finset (Fin n)) (k : ℕ) (hk : k ≤ n)
    (fs : List (Factor (Fin n) S)) :
    bucketSizes (nonReticOrder R k hk) fs =
      ScopeBounds.prefixBuckets R k hk (factorScopes fs) := by
  induction k generalizing fs with
  | zero => rfl
  | succ k ih =>
    let x : Fin n := ⟨k, by omega⟩
    by_cases h : x ∈ R
    · simpa [nonReticOrder, ScopeBounds.prefixBuckets, x, h] using ih (by omega) fs
    · simpa [nonReticOrder, ScopeBounds.prefixBuckets, bucketSizes, x, h,
        bucket_scope_bridge, elimination_scope_bridge] using congrArg
        (List.cons (bucketScope x fs).card) (ih (by omega) (eliminate x fs))

theorem mem_nonretic_order {n : ℕ} (R : Finset (Fin n)) (k : ℕ) (hk : k ≤ n)
    (v : Fin n) : v ∈ nonReticOrder R k hk ↔ v.val < k ∧ v ∉ R := by
  induction k with
  | zero => simp [nonReticOrder]
  | succ k ih =>
    let x : Fin n := ⟨k, by omega⟩
    by_cases hx : x ∈ R
    · simp only [nonReticOrder, show (⟨k, by omega⟩ : Fin n) = x from rfl, if_pos hx]
      rw [ih]
      constructor
      · rintro ⟨h, hv⟩; exact ⟨by omega, hv⟩
      · rintro ⟨h, hv⟩
        have hne : v.val ≠ k := by
          intro he
          have hev : v = x := Fin.ext he
          exact hv (hev.symm ▸ hx)
        exact ⟨by omega, hv⟩
    · simp only [nonReticOrder, show (⟨k, by omega⟩ : Fin n) = x from rfl,
        if_neg hx, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨h, hv⟩)
        · subst v; exact ⟨by simp [x], hx⟩
        · exact ⟨by omega, hv⟩
      · rintro ⟨h, hv⟩
        by_cases he : v.val = k
        · exact Or.inl (Fin.ext he)
        · exact Or.inr ⟨by omega, hv⟩

def fullOrder {n : ℕ} (R : Finset (Fin n)) : List (Fin n) :=
  nonReticOrder R n (le_refl n) ++ R.toList

theorem full_order_covers {n : ℕ} (R : Finset (Fin n)) (v : Fin n) : v ∈ fullOrder R := by
  by_cases h : v ∈ R
  · exact List.mem_append.2 (Or.inr (by simpa using h))
  · exact List.mem_append.2 (Or.inl ((mem_nonretic_order R n (le_refl n) v).2 ⟨v.isLt, h⟩))

theorem full_schedule_width {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (d : ℕ)
    (horder : ∀ u v, v ∈ M.children u → u.val < v.val)
    (hd : ∀ u, (M.children u).card ≤ d) :
    ∀ b ∈ bucketSizes (fullOrder (reticulations M.children)) (guardedCompile M vertices),
      b ≤ (reticulations M.children).card + d + 1 := by
  have h := guarded_compiler_width M vertices d horder hd
  intro b hb
  rw [fullOrder, bucket_sizes_append] at hb
  rcases List.mem_append.1 hb with hb | hb
  · rw [nonretic_order_buckets] at hb
    exact h.1 b hb
  · rw [nonretic_order_run] at hb
    have hlast := boundary_schedule_bound (reticulations M.children)
      (reticulations M.children).toList
      (runNonretic (reticulations M.children) p (le_refl p) (guardedCompile M vertices))
      (fun x hx => by simpa using hx) h.2 b hb
    omega

theorem full_schedule_exact {n m p k : ℕ} (M : Model n m p k)
    (vertices : List (Fin p)) (allVertices : ∀ v, v ∈ vertices)
    (a : Fin p → State m k) :
    total (run (fullOrder (reticulations M.children)) (guardedCompile M vertices)) a =
      sourceOptimum M vertices := by
  exact guarded_solver_exact M vertices _ allVertices
    (fun v _ => full_order_covers _ v) a

end
end ReticulateDP
