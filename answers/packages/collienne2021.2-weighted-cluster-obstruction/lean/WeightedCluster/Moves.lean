import WeightedCluster.Families

namespace WeightedCluster

noncomputable def p_to_q (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    RankEdge (P k j) (Q k j) := by
  classical
  let a : Fin (k + 2) := ⟨j - 1, by omega⟩
  let b : Fin (k + 2) := ⟨j, by omega⟩
  refine ⟨valid_P k j hjk, valid_Q k j hj hjk, a, b, ?_, ?_, ?_⟩
  · dsimp [a, b]; omega
  · rw [Set.disjoint_left]
    intro x hx hy
    change pRaw j (j - 1 + 1) x at hx
    change pRaw j (j + 1) x at hy
    simp only [pRaw] at hx hy
    omega
  · intro r
    by_cases ha : r = a
    · subst r
      rw [Equiv.swap_apply_left]
      ext x
      change qRaw j (j - 1 + 1) x ↔ pRaw j (j + 1) x
      simp only [qRaw, pRaw]
      omega
    · by_cases hb : r = b
      · subst r
        rw [Equiv.swap_apply_right]
        ext x
        change qRaw j (j + 1) x ↔ pRaw j (j - 1 + 1) x
        simp only [qRaw, pRaw]
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
        have hna : r.val ≠ j - 1 := by intro h; apply ha; apply Fin.ext; exact h
        have hnb : r.val ≠ j := by intro h; apply hb; apply Fin.ext; exact h
        ext x
        change qRaw j (r.val + 1) x ↔ pRaw j (r.val + 1) x
        simp only [qRaw, pRaw]
        omega

noncomputable def q_to_p (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    NNIEdge (Q k j) (P k (j - 1)) := by
  let a : Fin (k + 2) := ⟨j, by omega⟩
  let b : Fin (k + 2) := ⟨j + 1, by omega⟩
  refine ⟨valid_Q k j hj hjk, valid_P k (j - 1) (by omega), a, b, rfl, ?_, ?_, ?_, ?_⟩
  · intro he
    have hh : 0 ∈ Q k j a ↔ 0 ∈ P k (j - 1) a := by rw [he]
    change qRaw j (j + 1) 0 ↔ pRaw (j - 1) (j + 1) 0 at hh
    simp only [qRaw, pRaw] at hh
    omega
  · intro x hx
    change qRaw j (j + 1) x at hx
    change qRaw j (j + 2) x
    simp only [qRaw] at hx ⊢
    omega
  · intro x hx
    change pRaw (j - 1) (j + 1) x at hx
    change qRaw j (j + 2) x
    simp only [pRaw, qRaw] at hx ⊢
    omega
  · intro r hr
    have hne : r.val ≠ j := by intro h; apply hr; apply Fin.ext; exact h
    ext x
    change pRaw (j - 1) (r.val + 1) x ↔ qRaw j (r.val + 1) x
    simp only [pRaw, qRaw]
    omega

noncomputable def p_to_h (k : ℕ) : NNIEdge (source k) (H k k) := by
  let a : Fin (k + 2) := ⟨k, by omega⟩
  let b : Fin (k + 2) := ⟨k + 1, by omega⟩
  refine ⟨valid_P k k le_rfl, valid_H k k le_rfl, a, b, rfl, ?_, ?_, ?_, ?_⟩
  · intro he
    have hh : 1 ∈ source k a ↔ 1 ∈ H k k a := by rw [he]
    change pRaw k (k + 1) 1 ↔ hRaw k (k + 1) 1 at hh
    simp only [pRaw, hRaw] at hh
    omega
  · intro x hx
    change pRaw k (k + 1) x at hx
    change pRaw k (k + 2) x
    simp only [pRaw] at hx ⊢
    omega
  · intro x hx
    change hRaw k (k + 1) x at hx
    change pRaw k (k + 2) x
    simp only [hRaw, pRaw] at hx ⊢
    omega
  · intro r hr
    have hne : r.val ≠ k := by intro h; apply hr; apply Fin.ext; exact h
    ext x
    change hRaw k (r.val + 1) x ↔ pRaw k (r.val + 1) x
    simp only [hRaw, pRaw]
    omega

noncomputable def h_to_i (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    NNIEdge (H k j) (I k j) := by
  let a : Fin (k + 2) := ⟨j - 1, by omega⟩
  let b : Fin (k + 2) := ⟨j, by omega⟩
  refine ⟨valid_H k j hjk, valid_I k j hj hjk, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a, b]; omega
  · intro he
    have hh : 0 ∈ H k j a ↔ 0 ∈ I k j a := by rw [he]
    change hRaw j (j - 1 + 1) 0 ↔ iRaw j (j - 1 + 1) 0 at hh
    simp only [hRaw, iRaw] at hh
    omega
  · intro x hx
    change hRaw j (j - 1 + 1) x at hx
    change hRaw j (j + 1) x
    simp only [hRaw] at hx ⊢
    omega
  · intro x hx
    change iRaw j (j - 1 + 1) x at hx
    change hRaw j (j + 1) x
    simp only [iRaw, hRaw] at hx ⊢
    omega
  · intro r hr
    have hne : r.val ≠ j - 1 := by intro h; apply hr; apply Fin.ext; exact h
    ext x
    change iRaw j (r.val + 1) x ↔ hRaw j (r.val + 1) x
    simp only [iRaw, hRaw]
    omega

noncomputable def i_to_h (k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
    NNIEdge (I k j) (H k (j - 1)) := by
  let a : Fin (k + 2) := ⟨j, by omega⟩
  let b : Fin (k + 2) := ⟨j + 1, by omega⟩
  refine ⟨valid_I k j hj hjk, valid_H k (j - 1) (by omega), a, b, rfl, ?_, ?_, ?_, ?_⟩
  · intro he
    have hh : 1 ∈ I k j a ↔ 1 ∈ H k (j - 1) a := by rw [he]
    change iRaw j (j + 1) 1 ↔ hRaw (j - 1) (j + 1) 1 at hh
    simp only [iRaw, hRaw] at hh
    omega
  · intro x hx
    change iRaw j (j + 1) x at hx
    change iRaw j (j + 2) x
    simp only [iRaw] at hx ⊢
    omega
  · intro x hx
    change hRaw (j - 1) (j + 1) x at hx
    change iRaw j (j + 2) x
    simp only [hRaw, iRaw] at hx ⊢
    omega
  · intro r hr
    have hne : r.val ≠ j := by intro h; apply hr; apply Fin.ext; exact h
    ext x
    change hRaw (j - 1) (r.val + 1) x ↔ iRaw j (r.val + 1) x
    simp only [hRaw, iRaw]
    omega

noncomputable def h_zero_to_target (k : ℕ) : NNIEdge (H k 0) (target k) := by
  let a : Fin (k + 2) := ⟨0, by omega⟩
  let b : Fin (k + 2) := ⟨1, by omega⟩
  refine ⟨valid_H k 0 (by omega), valid_P k 0 (by omega), a, b, rfl, ?_, ?_, ?_, ?_⟩
  · intro he
    have hh : 1 ∈ H k 0 a ↔ 1 ∈ target k a := by rw [he]
    change hRaw 0 1 1 ↔ pRaw 0 1 1 at hh
    norm_num [hRaw, pRaw] at hh
  · intro x hx
    change hRaw 0 1 x at hx
    change hRaw 0 2 x
    simp only [hRaw] at hx ⊢
    omega
  · intro x hx
    change pRaw 0 1 x at hx
    change hRaw 0 2 x
    simp only [pRaw, hRaw] at hx ⊢
    omega
  · intro r hr
    have hne : r.val ≠ 0 := by intro h; apply hr; apply Fin.ext; exact h
    ext x
    change pRaw 0 (r.val + 1) x ↔ hRaw 0 (r.val + 1) x
    simp only [pRaw, hRaw]
    omega

theorem preserving_walk_aux (k j : ℕ) (hj : j ≤ k) :
    Walk (Contains cherry) (P k j) (target k) j j := by
  revert hj
  induction j with
  | zero =>
    intro hj
    exact Walk.nil (valid_P k 0 (by omega)) (contains_P k 0 (by omega))
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have hq : Walk (Contains cherry) (Q k (j + 1)) (target k) (j + 1) j :=
      Walk.nni (contains_Q k (j + 1) (by omega) hj)
        (q_to_p k (j + 1) (by omega) hj) (by simpa using hp)
    exact Walk.rank (contains_P k (j + 1) hj)
      (p_to_q k (j + 1) (by omega) hj) hq

theorem preserving_walk (k : ℕ) :
    Walk (Contains cherry) (source k) (target k) k k :=
  preserving_walk_aux k k le_rfl

theorem shortcut_aux (k j : ℕ) (hj : j ≤ k) :
    Walk Unrestricted (H k j) (target k) (2 * j + 1) 0 := by
  revert hj
  induction j with
  | zero =>
    intro hj
    exact Walk.nni trivial (h_zero_to_target k)
      (Walk.nil (valid_P k 0 (by omega)) trivial)
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    have hq := Walk.nni (allow := Unrestricted) trivial
      (i_to_h k (j + 1) (by omega) hj) (by simpa using hp)
    have hh := Walk.nni (allow := Unrestricted) trivial
      (h_to_i k (j + 1) (by omega) hj) hq
    convert hh using 1 <;> omega

theorem shortcut_walk (k : ℕ) :
    Walk Unrestricted (source k) (target k) (2 * k + 2) 0 := by
  have hh := Walk.nni (allow := Unrestricted) trivial (p_to_h k) (shortcut_aux k k le_rfl)
  convert hh using 1 <;> omega

end WeightedCluster
