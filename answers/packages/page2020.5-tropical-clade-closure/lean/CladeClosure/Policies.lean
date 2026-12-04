import CladeClosure.Paths

namespace CladeClosure

variable {R I : Type*} [Fintype R] [Fintype I] [Nonempty I] [DecidableEq I]

theorem rowMax_shift (A : R → I → ℝ) (x : I → ℝ) (r : R) (c : ℝ) :
    rowMax (fun r j => A r j + c) x r = rowMax A x r + c := by
  apply le_antisymm
  · apply finiteMax_le
    intro j
    have h := le_finiteMax (fun j => x j + A r j) j
    change x j + (A r j + c) ≤ rowMax A x r + c
    change x j + A r j ≤ rowMax A x r at h
    linarith
  · obtain ⟨j, hj⟩ := finiteMax_attained (fun j => x j + A r j)
    have h := le_finiteMax (fun j => x j + (A r j + c)) j
    change rowMax A x r = x j + A r j at hj
    change x j + (A r j + c) ≤ rowMax (fun r j => A r j + c) x r at h
    linarith

theorem policy_potential_iff (A B : R → I → ℝ) (σ : R → I)
    (δ : ℝ) (x : I → ℝ) :
    EdgePotential (policyEdge σ) (policyWeight A B σ δ) x ↔
      ∀ r k, A r k - B r (σ r) + δ ≤ x (σ r) - x k := by
  classical
  constructor
  · intro h r k
    have hr : r ∈ policyRows σ (σ r) := by simp [policyRows]
    have hn : (policyRows σ (σ r)).Nonempty := ⟨r, hr⟩
    have he := h k (σ r) hn
    have ht := Finset.le_sup' (fun i => A i k - B i (σ r) + δ) hr
    simp only [policyWeight, dif_pos hn] at he
    exact ht.trans he
  · intro h k j hj
    change (policyRows σ j).Nonempty at hj
    simp only [policyWeight, dif_pos hj]
    apply Finset.sup'_le
    intro r hr
    have heq : σ r = j := (Finset.mem_filter.mp hr).2
    simpa only [heq] using h r k

theorem matrix_margin_iff_policy (A B : R → I → ℝ) (δ : ℝ) (x : I → ℝ) :
    MatrixMargin A B δ x ↔
      ∃ σ : R → I, EdgePotential (policyEdge σ) (policyWeight A B σ δ) x := by
  classical
  constructor
  · intro h
    have hw : ∀ r, ∃ j, rowMax B x r = x j + B r j := fun r =>
      finiteMax_attained (fun j => x j + B r j)
    choose σ hσ using hw
    refine ⟨σ, (policy_potential_iff A B σ δ x).mpr ?_⟩
    intro r k
    have hk := le_finiteMax (fun j => x j + A r j) k
    have hr := h r
    change x k + A r k ≤ rowMax A x r at hk
    rw [hσ r] at hr
    linarith
  · rintro ⟨σ, hσ⟩ r
    have hp := (policy_potential_iff A B σ δ x).mp hσ
    have hb := le_finiteMax (fun j => x j + B r j) (σ r)
    have ha : rowMax A x r ≤ x (σ r) + B r (σ r) - δ := by
      apply finiteMax_le
      intro k
      have hk := hp r k
      linarith
    change x (σ r) + B r (σ r) ≤ rowMax B x r at hb
    linarith

theorem matrix_cycle_characterization (A B : R → I → ℝ) (δ : ℝ) :
    (∃ x, MatrixMargin A B δ x) ↔
      ∃ σ : R → I, NoPositiveSimpleCycles (policyEdge σ) (policyWeight A B σ δ) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ⟩ := (matrix_margin_iff_policy A B δ x).mp hx
    exact ⟨σ, potential_no_positive_cycles _ _ x hσ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, hx⟩ := (cycle_criterion _ _).mpr hσ
    exact ⟨x, (matrix_margin_iff_policy A B δ x).mpr ⟨σ, hx⟩⟩

theorem policyWeight_shift (A B : R → I → ℝ) (σ : R → I) (δ : ℝ)
    (k j : I) (hj : policyEdge σ k j) :
    policyWeight A B σ δ k j = policyWeight A B σ 0 k j + δ := by
  classical
  change (policyRows σ j).Nonempty at hj
  simp only [policyWeight, dif_pos hj, add_zero]
  apply le_antisymm
  · apply Finset.sup'_le
    intro r hr
    have h := Finset.le_sup' (fun r => A r k - B r j) hr
    linarith
  · have h : (policyRows σ j).sup' hj (fun r => A r k - B r j) ≤
        (policyRows σ j).sup' hj (fun r => A r k - B r j + δ) - δ := by
      apply Finset.sup'_le
      intro r hr
      have ht := Finset.le_sup' (fun r => A r k - B r j + δ) hr
      linarith
    linarith

theorem policy_walk_shift (A B : R → I → ℝ) (σ : R → I) (δ : ℝ)
    (v : I) (p : List I) (hp : backValid (policyEdge σ) v p) :
    backWeight (policyWeight A B σ δ) v p =
      backWeight (policyWeight A B σ 0) v p + (p.length : ℝ) * δ := by
  induction p generalizing v with
  | nil => simp [backWeight]
  | cons a p ih =>
      rw [backWeight, backWeight, policyWeight_shift A B σ δ a v hp.1, ih a hp.2]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

theorem cycle_cap_iff (A B : R → I → ℝ) (σ : R → I) (δ : ℝ)
    (c : SimpleBackCycle (policyEdge σ)) :
    backWeight (policyWeight A B σ δ) c.1.1 (c.1.2.1 ++ [c.1.1]) ≤ 0 ↔
      δ ≤ cycleCap A B σ c := by
  rw [policy_walk_shift A B σ δ _ _ c.2.2]
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  have hn : 0 < (c.1.2.1.length : ℝ) + 1 := by positivity
  unfold cycleCap
  rw [le_div_iff₀ hn]
  constructor <;> intro h <;> nlinarith

theorem policy_value_iff [Nonempty R] (A B : R → I → ℝ)
    (σ : R → I) (δ : ℝ) :
    NoPositiveSimpleCycles (policyEdge σ) (policyWeight A B σ δ) ↔
      δ ≤ policyValue A B σ := by
  classical
  constructor
  · intro h
    have hcap : ∀ c : SimpleBackCycle (policyEdge σ), δ ≤ cycleCap A B σ c := by
      intro c
      apply (cycle_cap_iff A B σ δ c).mp
      exact h c.1.1 c.1.2.1 (List.nodup_cons.mpr ⟨c.2.1, c.1.2.2⟩) c.2.2
    have hm : finiteMax (fun c : SimpleBackCycle (policyEdge σ) => -cycleCap A B σ c) ≤ -δ := by
      apply finiteMax_le
      intro c
      have hc := hcap c
      linarith
    unfold policyValue
    linarith
  · intro h v p hnod hp
    let c : SimpleBackCycle (policyEdge σ) :=
      ⟨(v, ⟨p, hnod.of_cons⟩), ⟨(List.nodup_cons.mp hnod).1, hp⟩⟩
    have hm := le_finiteMax (fun c : SimpleBackCycle (policyEdge σ) => -cycleCap A B σ c) c
    have hcap : δ ≤ cycleCap A B σ c := by
      unfold policyValue at h
      linarith
    exact (cycle_cap_iff A B σ δ c).mpr hcap

theorem exact_matrix_optimum [Nonempty R] (A B : R → I → ℝ) (δ : ℝ) :
    (∃ x, MatrixMargin A B δ x) ↔ δ ≤ matrixOptimum A B := by
  letI : Fintype (R → I) := Fintype.ofFinite _
  rw [matrix_cycle_characterization]
  constructor
  · rintro ⟨σ, hσ⟩
    have hvalue := (policy_value_iff A B σ δ).mp hσ
    exact hvalue.trans (le_finiteMax (fun σ : R → I => policyValue A B σ) σ)
  · intro h
    obtain ⟨σ, hσ⟩ := finiteMax_attained (fun σ : R → I => policyValue A B σ)
    refine ⟨σ, (policy_value_iff A B σ δ).mpr ?_⟩
    change matrixOptimum A B = policyValue A B σ at hσ
    simpa only [hσ] using h

theorem matrix_optimum_attained [Nonempty R] (A B : R → I → ℝ) :
    ∃ x, MatrixMargin A B (matrixOptimum A B) x := by
  exact (exact_matrix_optimum A B (matrixOptimum A B)).mpr le_rfl

theorem strict_iff_positive_optimum [Nonempty R] (A B : R → I → ℝ) :
    (∃ x, StrictMatrix A B x) ↔ 0 < matrixOptimum A B := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    let δ := -finiteMax (fun r => -(rowMax B x r - rowMax A x r))
    have hδ : 0 < δ := by
      have hneg : finiteMax (fun r => -(rowMax B x r - rowMax A x r)) < 0 := by
        apply (finiteMax_lt_iff _ _).mpr
        intro r
        have hr := hx r
        linarith
      dsimp [δ]
      linarith
    have hmargin : MatrixMargin A B δ x := by
      intro r
      have hr := le_finiteMax (fun r => -(rowMax B x r - rowMax A x r)) r
      dsimp [δ]
      linarith
    exact hδ.trans_le ((exact_matrix_optimum A B δ).mp ⟨x, hmargin⟩)
  · intro h
    obtain ⟨x, hx⟩ := matrix_optimum_attained A B
    refine ⟨x, fun r => ?_⟩
    have hr := hx r
    exact (lt_add_of_pos_right _ h).trans_le hr

end CladeClosure
