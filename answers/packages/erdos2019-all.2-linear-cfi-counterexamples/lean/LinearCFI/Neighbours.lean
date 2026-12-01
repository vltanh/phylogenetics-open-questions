import LinearCFI.Local

namespace LinearCFI

variable {m : ℕ}

theorem first_flags : isLeft (first m) = true ∧ isRight (first m) = false := by
  simp [isLeft, isRight, first]

theorem last_flags : isLeft (last m) = false ∧ isRight (last m) = true := by
  simp [isLeft, isRight, last]

theorem before_last {v : Block m} (hv : v.val < m + 1) :
    isRight v = false ∧ oddCharge m v = false := by
  simp [isRight, oddCharge, ne_of_lt hv]

theorem after_first {v : Block m} (hv : 0 < v.val) : isLeft v = false := by
  simp [isLeft, Nat.ne_of_gt hv]

theorem same_block_adj (c : Block m → Bool) (v : Block m) (a b : Fin 10) :
    Adj c (vertexAt v a) (vertexAt v b) ↔ LocalAdj (isLeft v) (isRight v) (c v) a b := by
  have hn : v.val + 1 ≠ v.val := by omega
  simp [Adj, Connector, vertexAt, hn]

/-- Every neighbour of a middle vertex or of the ordinary pendant lies in
its own block. This follows from the literal connector endpoints. -/
theorem local_only (c : Block m → Bool) (v : Block m) (s : Fin 10)
    (h4 : s ≠ 4) (h5 : s ≠ 5) (h6 : s ≠ 6) (h7 : s ≠ 7) (u : Vertex m) :
    Adj c (vertexAt v s) u ↔
      v = u.1 ∧ LocalAdj (isLeft v) (isRight v) (c v) s u.2 := by
  constructor
  · rintro (h | h | h)
    · exact h
    · rcases h.2 with ⟨h,_⟩ | ⟨h,_⟩
      · exact False.elim (h6 h)
      · exact False.elim (h7 h)
    · rcases h.2 with ⟨_,h⟩ | ⟨_,h⟩
      · exact False.elim (h4 h)
      · exact False.elim (h5 h)
  · exact Or.inl

theorem local_three (c : Block m → Bool) (v : Block m) (s a b d : Fin 10)
    (h4 : s ≠ 4) (h5 : s ≠ 5) (h6 : s ≠ 6) (h7 : s ≠ 7)
    (hl : ∀ t, LocalAdj (isLeft v) (isRight v) (c v) s t ↔ t=a ∨ t=b ∨ t=d)
    (u : Vertex m) :
    Adj c (vertexAt v s) u ↔ u=vertexAt v a ∨ u=vertexAt v b ∨ u=vertexAt v d := by
  rcases u with ⟨w,t⟩
  rw [local_only c v s h4 h5 h6 h7, hl]
  simp [vertexAt, Prod.ext_iff, eq_comm, and_or_left]

theorem pendant_neighbour (c : Block m → Bool) (v : Block m) (u : Vertex m) :
    Adj c (vertexAt v 9) u ↔ u = vertexAt v 8 := by
  rcases u with ⟨w,t⟩
  rw [local_only c v 9 (by decide) (by decide) (by decide) (by decide), local_pendant]
  simp [vertexAt, Prod.ext_iff, eq_comm]

theorem left_leaf_neighbour (c : Block m → Bool) (u : Vertex m) :
    Adj c (vertexAt (first m) 5) u ↔ u = vertexAt (first m) 4 := by
  rcases u with ⟨v,t⟩
  fin_cases t <;>
    simp [Adj, Connector, vertexAt, first, isLeft, local_left_leaf, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff] <;>
    omega

theorem right_leaf_neighbour (c : Block m → Bool) (u : Vertex m) :
    Adj c (vertexAt (last m) 7) u ↔ u = vertexAt (last m) 6 := by
  rcases u with ⟨v,t⟩
  fin_cases t <;>
    simp [Adj, Connector, vertexAt, last, isRight, local_right_leaf, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff] <;>
    omega

theorem leaf_neighbour (c : Block m → Bool) (x : Label m) (u : Vertex m) :
    Adj c (labelVertex x) u ↔ u = leafParent x := by
  cases x with
  | inl v => exact pendant_neighbour c v u
  | inr b => cases b
             · exact left_leaf_neighbour c u
             · exact right_leaf_neighbour c u

theorem z_neighbours (c : Block m → Bool) (v : Block m) (u : Vertex m) :
    Adj c (vertexAt v 8) u ↔ u=vertexAt v 0 ∨ u=vertexAt v 2 ∨ u=vertexAt v 9 :=
  local_three c v 8 0 2 9 (by decide) (by decide) (by decide) (by decide)
    (local_z _ _ _) u

theorem first_l0_neighbours (c : Block m → Bool) (u : Vertex m) :
    Adj c (vertexAt (first m) 4) u ↔
      u=vertexAt (first m) 0 ∨ u=vertexAt (first m) 1 ∨ u=vertexAt (first m) 5 := by
  rcases u with ⟨j,t⟩
  fin_cases t <;>
    simp [Adj, Connector, vertexAt, local_l0, first, isLeft, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega

theorem m0_neighbours (c : Block m → Bool) (v : Block m) (hc : c v=false) (u : Vertex m) :
    Adj c (vertexAt v 0) u ↔ u=vertexAt v 4 ∨ u=vertexAt v 8 ∨ u=vertexAt v 6 := by
  apply local_three c v 0 4 8 6 (by decide) (by decide) (by decide) (by decide)
  simpa only [hc] using local_m0_even (isLeft v) (isRight v)

theorem m1_neighbours (c : Block m → Bool) (v : Block m)
    (hr : isRight v=false) (hc : c v=false) (u : Vertex m) :
    Adj c (vertexAt v 1) u ↔ u=vertexAt v 4 ∨ u=vertexAt v 3 ∨ u=vertexAt v 7 := by
  apply local_three c v 1 4 3 7 (by decide) (by decide) (by decide) (by decide)
  simpa only [hc, hr] using local_m1_even (isLeft v)

theorem left0_neighbours (c : Block m → Bool) (v w : Block m)
    (hvw : w.val + 1 = v.val) (u : Vertex m) :
    Adj c (vertexAt v 4) u ↔ u=vertexAt v 0 ∨ u=vertexAt v 1 ∨ u=vertexAt w 6 := by
  have hl : isLeft v=false := after_first (by omega)
  rcases u with ⟨j,t⟩
  fin_cases t <;>
    simp [Adj, Connector, vertexAt, local_l0, hl, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega

theorem left1_neighbours (c : Block m → Bool) (v w : Block m)
    (hvw : w.val + 1 = v.val) (u : Vertex m) :
    Adj c (vertexAt v 5) u ↔ u=vertexAt v 2 ∨ u=vertexAt v 3 ∨ u=vertexAt w 7 := by
  have hl : isLeft v=false := after_first (by omega)
  rcases u with ⟨j,t⟩
  fin_cases t <;>
    simp [Adj, Connector, vertexAt, local_l1, hl, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega

theorem right0_neighbours (c : Block m → Bool) (v w : Block m)
    (hvw : v.val + 1 = w.val) (hc : c v=false) (u : Vertex m) :
    Adj c (vertexAt v 6) u ↔ u=vertexAt v 0 ∨ u=vertexAt v 3 ∨ u=vertexAt w 4 := by
  have hr : isRight v=false := (before_last (by have := w.isLt; omega)).1
  rcases u with ⟨j,t⟩
  fin_cases t <;>
    simp [Adj, Connector, vertexAt, local_r0_even, hc, hr, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega

theorem right1_neighbours (c : Block m → Bool) (v w : Block m)
    (hvw : v.val + 1 = w.val) (hc : c v=false) (u : Vertex m) :
    Adj c (vertexAt v 7) u ↔ u=vertexAt v 1 ∨ u=vertexAt v 2 ∨ u=vertexAt w 5 := by
  have hr : isRight v=false := (before_last (by have := w.isLt; omega)).1
  rcases u with ⟨j,t⟩
  fin_cases t <;>
    simp [Adj, Connector, vertexAt, local_r1_even, hc, hr, Prod.ext_iff, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> omega

theorem common_l0_z (c : Block m → Bool) (v : Block m) (u : Vertex m)
    (hl : Adj c (vertexAt v 4) u) (hz : Adj c (vertexAt v 8) u) : u=vertexAt v 0 := by
  rcases u with ⟨w,t⟩
  obtain ⟨he,hz⟩ := (local_only c v 8 (by decide) (by decide) (by decide) (by decide) _).mp hz
  change v=w at he
  subst w
  have hl := (same_block_adj c v 4 t).mp hl
  exact congrArg (vertexAt v) (local_common_l0_z _ _ _ t hl hz)

theorem common_l1_z (c : Block m → Bool) (v : Block m) (hv : 0<v.val) (u : Vertex m)
    (hl : Adj c (vertexAt v 5) u) (hz : Adj c (vertexAt v 8) u) : u=vertexAt v 2 := by
  rcases u with ⟨w,t⟩
  obtain ⟨he,hz⟩ := (local_only c v 8 (by decide) (by decide) (by decide) (by decide) _).mp hz
  change v=w at he
  subst w
  have hl := (same_block_adj c v 5 t).mp hl
  rw [after_first hv] at hl hz
  exact congrArg (vertexAt v) (local_common_l1_z _ _ t hl hz)

theorem first_triple (c : Block m → Bool) (hc : c (first m)=false) (u : Vertex m)
    (h1 : Adj c (vertexAt (first m) 1) u) (h2 : Adj c (vertexAt (first m) 2) u)
    (h6 : Adj c (vertexAt (first m) 6) u) : u=vertexAt (first m) 3 := by
  rcases u with ⟨w,t⟩
  obtain ⟨he,h1⟩ := (local_only c (first m) 1
    (by decide) (by decide) (by decide) (by decide) _).mp h1
  change first m=w at he
  subst w
  have h2 := (same_block_adj c (first m) 2 t).mp h2
  have h6 := (same_block_adj c (first m) 6 t).mp h6
  rw [(first_flags (m := m)).1, (first_flags (m := m)).2, hc] at h1 h2 h6
  exact congrArg (vertexAt (first m)) (local_first_triple t h1 h2 h6)

end LinearCFI
