import BoundedReconstruction.Defs

namespace BoundedReconstruction

variable {V : Type*} [SemilatticeInf V] [OrderBot V]

namespace RootedTree

variable (T : RootedTree V)

theorem depth_mono : Monotone T.depth := T.depth_strict.monotone

theorem depth_nonneg (x : V) : 0 ≤ T.depth x := by
  simpa only [T.depth_bot] using T.depth_mono (bot_le : (⊥ : V) ≤ x)

theorem dist_nonneg (x y : V) : 0 ≤ T.dist x y := by
  have hx := T.depth_mono (inf_le_left : x ⊓ y ≤ x)
  have hy := T.depth_mono (inf_le_right : x ⊓ y ≤ y)
  dsimp [dist]
  linarith

theorem dist_symm (x y : V) : T.dist x y = T.dist y x := by
  simp only [dist, inf_comm]
  ring

@[simp] theorem dist_self (x : V) : T.dist x x = 0 := by
  simp only [dist, inf_idem]
  ring

@[simp] theorem dist_bot (x : V) : T.dist ⊥ x = T.depth x := by
  simp [dist, T.depth_bot]

@[simp] theorem dist_to_bot (x : V) : T.dist x ⊥ = T.depth x := by
  rw [T.dist_symm, T.dist_bot]

theorem dist_of_le {x y : V} (h : x ≤ y) :
    T.dist x y = T.depth y - T.depth x := by
  simp only [dist, inf_of_le_left h]
  ring

theorem dist_triangle (x y z : V) : T.dist x z ≤ T.dist x y + T.dist y z := by
  have hy₁ := T.depth_mono (inf_le_right : x ⊓ y ≤ y)
  have hy₂ := T.depth_mono (inf_le_left : y ⊓ z ≤ y)
  rcases T.ancestors_linear (inf_le_right : x ⊓ y ≤ y)
      (inf_le_left : y ⊓ z ≤ y) with h | h
  · have h' : x ⊓ y ≤ x ⊓ z :=
      le_inf inf_le_left (le_trans h inf_le_right)
    have hh := T.depth_mono h'
    dsimp [dist]
    linarith
  · have h' : y ⊓ z ≤ x ⊓ z :=
      le_inf (le_trans h inf_le_left) inf_le_right
    have hh := T.depth_mono h'
    dsimp [dist]
    linarith

theorem ancestor_of_depth_le {x y z : V} (hx : x ≤ z) (hy : y ≤ z)
    (h : T.depth x ≤ T.depth y) : x ≤ y := by
  rcases T.ancestors_linear hx hy with hxy | hyx
  · exact hxy
  · by_contra hn
    have hlt : y < x := lt_of_le_not_ge hyx hn
    exact (not_lt_of_ge h) (T.depth_strict hlt)

theorem eq_of_le_of_depth_eq {x y : V} (hxy : x ≤ y)
    (h : T.depth x = T.depth y) : x = y := by
  apply le_antisymm hxy
  exact T.ancestor_of_depth_le le_rfl hxy h.ge

include T in
theorem child_le {u b v c : V} (he : Edge u b) (hb : b ≤ c)
    (hv : v ≤ c) (huv : u < v) : b ≤ v := by
  rcases T.ancestors_linear hb hv with h | h
  · exact h
  · by_contra hn
    exact he.2 v huv (lt_of_le_not_ge h hn)

include T in
theorem meet_outside_le {u b a z : V} (he : Edge u b) (ha : b ≤ a)
    (hz : ¬ b ≤ z) : a ⊓ z ≤ u := by
  rcases T.ancestors_linear (inf_le_left : a ⊓ z ≤ a)
      (le_trans he.1.le ha) with h | h
  · exact h
  · by_contra hn
    have hlt : u < a ⊓ z := lt_of_le_not_ge h hn
    have hb := T.child_le he ha inf_le_left hlt
    exact hz (le_trans hb inf_le_right)

end RootedTree

variable [Fintype V]

/-- Select the first original edge crossing a metric radius on a root path.
No bound on that edge's length is assumed. -/
theorem first_crossing (T : RootedTree V) {u c : V} {r : ℝ}
    (huc : u ≤ c) (hr : 0 ≤ r) (hc : r < T.depth c - T.depth u) :
    ∃ p v, u ≤ p ∧ Edge p v ∧ v ≤ c ∧
      T.depth p - T.depth u ≤ r ∧ r < T.depth v - T.depth u := by
  classical
  let A : Finset V := Finset.univ.filter
    (fun p => u ≤ p ∧ p ≤ c ∧ T.depth p - T.depth u ≤ r)
  have huA : u ∈ A := by simp [A, huc, hr]
  obtain ⟨p, hpA, hpmax⟩ := Finset.exists_max_image A T.depth ⟨u, huA⟩
  have hp := (Finset.mem_filter.mp hpA).2
  have hpc : p < c := by
    apply lt_of_le_of_ne hp.2.1
    intro h
    subst p
    exact (not_lt_of_ge hp.2.2) hc
  let B : Finset V := Finset.univ.filter (fun v => p < v ∧ v ≤ c)
  have hcB : c ∈ B := by simp [B, hpc]
  obtain ⟨v, hvB, hvmin⟩ := Finset.exists_min_image B T.depth ⟨c, hcB⟩
  have hv := (Finset.mem_filter.mp hvB).2
  have hedge : Edge p v := by
    refine ⟨hv.1, ?_⟩
    intro z hpz hzv
    have hzB : z ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpz, le_trans hzv.le hv.2⟩
    exact (not_lt_of_ge (hvmin z hzB)) (T.depth_strict hzv)
  have hvfar : r < T.depth v - T.depth u := by
    by_contra hn
    have hvA : v ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_trans hp.1 hv.1.le, hv.2, le_of_not_gt hn⟩
    exact (not_lt_of_ge (hpmax v hvA)) (T.depth_strict hv.1)
  exact ⟨p, v, hp.1, hedge, hv.2, hp.2.2, hvfar⟩

theorem child_on_path (T : RootedTree V) {u c : V} (huc : u < c) :
    ∃ b, Edge u b ∧ b ≤ c := by
  have hfar : (0 : ℝ) < T.depth c - T.depth u := by
    have := T.depth_strict huc
    linarith
  obtain ⟨p, b, hup, he, hbc, hp, _⟩ := first_crossing T huc.le (le_refl 0) hfar
  have heq : u = p := T.eq_of_le_of_depth_eq hup (by
    have := T.depth_mono hup
    linarith)
  subst p
  exact ⟨b, he, hbc⟩

/-- Main net lemma.  Every directed branch containing a center contains a
center within g+2r of its start.  Re-root at an induced-edge endpoint to get
the paper's induced edge-depth bound, including edges formed by suppression. -/
theorem net_child_bound (T : RootedTree V) (L : Set V) (C : Finset V)
    {g r : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r)
    (hd : DepthBound T L g) (hcover : Covers T L C r)
    {u b : V} (he : Edge u b) (hc : ∃ c ∈ C, b ≤ c) :
    ∃ c ∈ C, b ≤ c ∧ T.depth c - T.depth u ≤ g + 2 * r := by
  classical
  obtain ⟨c, hcC, hbc⟩ := hc
  by_cases hnear : T.depth c - T.depth u ≤ r
  · exact ⟨c, hcC, hbc, by linarith⟩
  · obtain ⟨p, v, hup, hpv, hvc, hpnear, hvfar⟩ :=
      first_crossing T (le_trans he.1.le hbc) hr (lt_of_not_ge hnear)
    have hbv : b ≤ v := T.child_le he hbc hvc (lt_of_le_of_lt hup hpv.1)
    obtain ⟨a, haL, hva, hag⟩ := hd p v hpv
    have hba := le_trans hbv hva
    have hdeep : r < T.depth a - T.depth u := by
      have := T.depth_mono hva
      linarith
    have hupper : T.depth a - T.depth u ≤ g + r := by linarith
    obtain ⟨y, hyC, hay⟩ := hcover a haL
    have hby : b ≤ y := by
      by_contra hn
      have hm := T.depth_mono (T.meet_outside_le he hba hn)
      have hmy := T.depth_mono (inf_le_right : a ⊓ y ≤ y)
      dsimp [RootedTree.dist] at hay
      linarith
    refine ⟨y, hyC, hby, ?_⟩
    have hma := T.depth_mono (inf_le_left : a ⊓ y ≤ a)
    dsimp [RootedTree.dist] at hay
    linarith

end BoundedReconstruction
