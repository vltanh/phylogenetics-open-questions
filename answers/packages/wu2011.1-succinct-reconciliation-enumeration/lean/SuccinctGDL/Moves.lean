import SuccinctGDL.Locality

set_option autoImplicit false

namespace SuccinctGDL.Gene

variable {n : ℕ} (G : Gene n)

theorem canRaise_iff_strict {S : Species} {label f : Fin n → Path} (u : Fin n)
    (hf : G.Reconciles S label f) :
    G.CanRaise f u ↔ u ∈ G.internal ∧ f u ≠ [] ∧
      (u = G.root ∨ f u ≠ f (G.parent u)) := by
  by_cases hu : u = G.root
  · simp [CanRaise, hu]
  · have hb : Below (f u) (f (G.parent u)) :=
      hf.2.2 (G.parent u) u (G.child_of_nonroot hu)
    constructor
    · rintro ⟨hi, he, hr | hp⟩
      · exact (hu hr).elim
      · exact ⟨hi, he, Or.inr ((below_up_iff_ne hb he).mp hp)⟩
    · rintro ⟨hi, he, hr | hp⟩
      · exact (hu hr).elim
      · exact ⟨hi, he, Or.inr ((below_up_iff_ne hb he).mpr hp)⟩

theorem duplication_bounds (f : Fin n → Path) (v : Fin n) :
    0 ≤ G.duplication f v ∧ G.duplication f v ≤ 1 := by
  classical
  unfold duplication
  split_ifs <;> norm_num

theorem old_below_raised (f : Fin n → Path) (u x : Fin n) :
    Below (f x) (raised f u x) := by
  classical
  by_cases hx : x = u
  · simpa [raised, hx] using below_up (f u)
  · simpa [raised, hx] using below_refl (f x)

/-- A legal local edit preserves the actual finite tree reconciliation constraints. -/
theorem raised_reconciles {S : Species} {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hu : G.CanRaise f u) :
    G.Reconciles S label (raised f u) := by
  classical
  obtain ⟨hmem, hleaf, horder⟩ := hf
  obtain ⟨hint, hnonempty, hparent⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = u
    · rcases path_cases (f u) with h | ⟨p, b, h⟩
      · exact (hnonempty h).elim
      · have hp := S.parent_mem p b (by simpa [h] using hmem u)
        simpa [raised, hv, h] using hp
    · simpa [raised, hv] using hmem v
  · intro v hv
    have hne : v ≠ u := by
      intro h
      subst v
      exact hv hint
    simpa [raised, hne] using hleaf v hv
  · intro v c hc
    by_cases hv : v = u
    · subst v
      have hcu : c ≠ u := G.child_ne hc
      simpa [raised, hcu] using below_trans (horder u c hc) (below_up (f u))
    · by_cases hcu : c = u
      · have hp : G.parent u = v := by simpa [hcu] using G.parent_of_child hc
        have hbelow : Below (up (f u)) (f v) := by
          rcases hparent with hroot | hh
          · have hpu : G.parent u = u := by simpa [hroot] using G.root_parent
            exact (hv (hp.symm.trans hpu)).elim
          · simpa [hp] using hh
        simpa [raised, hv, hcu] using hbelow
      · simpa [raised, hv, hcu] using horder v c hc

/-- A raised internal vertex has its two children in one daughter branch. -/
theorem raised_duplication_self {S : Species} {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hi : u ∈ G.internal) (hne : f u ≠ []) :
    G.duplication (raised f u) u = 1 := by
  classical
  have hl : G.left u ∈ G.children u := by simp [children, hi]
  have hr : G.right u ∈ G.children u := by simp [children, hi]
  have hlu := G.child_ne hl
  have hru := G.child_ne hr
  rcases path_cases (f u) with h | ⟨p, b, h⟩
  · exact (hne h).elim
  · have hleft : Below (f (G.left u)) (p ++ [b]) := by simpa [h] using hf.2.2 u _ hl
    have hright : Below (f (G.right u)) (p ++ [b]) := by simpa [h] using hf.2.2 u _ hr
    have hsep := not_separated_same_branch b hleft hright
    simp [duplication, hi, raised, hlu, hru, h, hsep]

/-- The D-i/D-ii indicator never decreases in a legal upward move. -/
theorem duplication_mono_raise {S : Species} {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hu : G.CanRaise f u) (v : Fin n) :
    G.duplication f v ≤ G.duplication (raised f u) v := by
  classical
  by_cases hv : v = u
  · subst v
    rw [G.raised_duplication_self hf hu.1 hu.2.1]
    exact (G.duplication_bounds f u).2
  · by_cases hi : v ∈ G.internal
    · by_cases hs : Separated (f v) (f (G.left v)) (f (G.right v))
      · simpa [duplication, hs] using (G.duplication_bounds (raised f u) v).1
      · have hnew : ¬Separated (raised f u v)
            (raised f u (G.left v)) (raised f u (G.right v)) := by
          intro hh
          have hh' : Separated (f v) (raised f u (G.left v))
              (raised f u (G.right v)) := by simpa [raised, hv] using hh
          exact hs (separated_of_below hh'
            (old_below_raised f u (G.left v)) (old_below_raised f u (G.right v)))
        simp [duplication, hi, hs, hnew]
    · simp [duplication, hi]

/-- Arbitrary nonnegative vertex weights preserve monotonicity. -/
theorem increment_nonnegative (w : Fin n → ℕ) {S : Species}
    {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hu : G.CanRaise f u) :
    0 ≤ G.increment w f u := by
  classical
  apply Finset.sum_nonneg
  intro v _
  apply sub_nonneg.mpr
  exact mul_le_mul_of_nonneg_left (G.duplication_mono_raise hf hu v) (by positivity)

/-- The familiar three increments 0,1,2 are derived from the model, not assumed. -/
theorem unit_increment_bounds {S : Species} {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hu : G.CanRaise f u) :
    0 ≤ G.increment (fun _ => 1) f u ∧ G.increment (fun _ => 1) f u ≤ 2 := by
  classical
  refine ⟨G.increment_nonnegative (fun _ => 1) hf hu, ?_⟩
  have hterm : ∀ v ∈ G.changedScores u,
      G.score (fun _ => 1) (raised f u) v - G.score (fun _ => 1) f v ≤ (1 : ℤ) := by
    intro v _
    have h0 := (G.duplication_bounds f v).1
    have h1 := (G.duplication_bounds (raised f u) v).2
    simpa [score] using (show G.duplication (raised f u) v - G.duplication f v ≤ 1 by omega)
  have hsum := Finset.sum_le_sum hterm
  have hcard : (G.changedScores u).card ≤ 2 := by
    exact Finset.card_le_two
  have hcast : ((G.changedScores u).card : ℤ) ≤ 2 := by exact_mod_cast hcard
  simpa [increment] using (hsum.trans (by simpa using hcast))

/-- The query threshold characterizes genuine legal in-budget child maps. -/
theorem eligible_iff (w : Fin n → ℕ) (f : Fin n → Path)
    (cursor : ℕ) (bound : ℤ) (v : Fin n) :
    v ∈ G.eligible w f cursor bound ↔
      cursor ≤ v.val ∧ G.CanRaise f v ∧ G.cost w (raised f v) ≤ bound := by
  classical
  have hcost := G.cost_change_eq_increment w f v
  have hmem : v ∈ G.eligible w f cursor bound ↔
      cursor ≤ v.val ∧ AdmissibleKey (G.key w f v) (bound - G.cost w f) := by
    unfold eligible
    exact Finset.mem_filter_univ v
  rw [hmem]
  by_cases hv : G.CanRaise f v
  · simp only [key, if_pos hv, AdmissibleKey, Option.some.injEq]
    constructor
    · rintro ⟨hc, d, hd, hb⟩
      subst d
      exact ⟨hc, hv, by omega⟩
    · rintro ⟨hc, _, hb⟩
      exact ⟨hc, G.increment w f v, rfl, by omega⟩
  · simp [key, hv, AdmissibleKey]

end SuccinctGDL.Gene
