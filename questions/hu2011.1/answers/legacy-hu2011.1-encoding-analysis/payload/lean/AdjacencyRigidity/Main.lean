import AdjacencyRigidity.Matching

namespace AdjacencyRigidity
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem gain_eq (q : Matching α → Matching α → ℝ) (M : Matching α)
    {a b : α} (hab : a ≠ b) (hold : M.mate a ≠ b) :
    gain q M a b = q M (force M a b) := by
  classical
  let target : {N : Matching α // DCJ M N ∧ N.mate a = b} :=
    ⟨force M a b, ⟨a, b, hab, hold, rfl⟩, force_left M hab⟩
  letI : Unique {N : Matching α // DCJ M N ∧ N.mate a = b} := {
    default := target
    uniq := by
      intro N
      apply Subtype.ext
      exact creation_unique hold N.property.1 N.property.2 }
  simp only [gain, Fintype.sum_unique] <;> rfl

/-- The DCJ successors that destroy an existing adjacency are indexed exactly
by the new partner of its first endpoint. -/
def lossEquiv (M : Matching α) {a b : α} (present : M.mate a = b) :
    {N : Matching α // DCJ M N ∧ N.mate a ≠ b} ≃ {x : α // x ≠ a ∧ x ≠ b} where
  toFun N := ⟨N.val.mate a, N.val.noFixed a, N.property.2⟩
  invFun x := ⟨force M a x.val,
    ⟨a, x.val, x.property.1.symm, by simpa only [present] using x.property.2.symm, rfl⟩,
    by simpa only [force_left M x.property.1.symm] using x.property.2⟩
  left_inv N := by
    apply Subtype.ext
    symm
    exact creation_unique (by simpa only [present] using N.property.2.symm)
      N.property.1 rfl
  right_inv x := by
    apply Subtype.ext
    exact force_left M x.property.1.symm

theorem partner_card {a b : α} (hab : a ≠ b) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
  classical
  rw [Fintype.card_subtype]
  have hset : Finset.univ.filter (fun x : α => x ≠ a ∧ x ≠ b) =
      Finset.univ \ {a, b} := by
    ext x
    simp
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [hab]

theorem loss_eq (q : Matching α → Matching α → ℝ) (M : Matching α)
    {a b : α} (hab : a ≠ b) (present : M.mate a = b) {c : ℝ}
    (uniform : ∀ N, DCJ M N → q M N = c) :
    loss q M a b = (Fintype.card α - 2 : ℕ) * c := by
  classical
  have hc : Fintype.card {N : Matching α // DCJ M N ∧ N.mate a ≠ b} =
      Fintype.card α - 2 := (Fintype.card_congr (lossEquiv M present)).trans (partner_card hab)
  unfold loss
  calc
    (∑ N : {N : Matching α // DCJ M N ∧ N.mate a ≠ b}, q M N.val) =
        ∑ _N : {N : Matching α // DCJ M N ∧ N.mate a ≠ b}, c := by
      apply Finset.sum_congr rfl
      intro N _
      exact uniform N.val N.property.1
    _ = (Fintype.card α - 2 : ℕ) * c := by simp [hc]

theorem uniform_lumpable (q : Matching α → Matching α → ℝ)
    (h : Uniform q) : AdjacencyLumpable q := by
  rcases h with ⟨c, hc⟩
  intro a b hab
  constructor
  · intro M N hM hN
    rw [gain_eq q M hab hM, gain_eq q N hab hN]
    exact (hc M _ ⟨a, b, hab, hM, rfl⟩).trans (hc N _ ⟨a, b, hab, hN, rfl⟩).symm
  · intro M N hM hN
    rw [loss_eq q M hab hM (hc M), loss_eq q N hab hN (hc N)]

/-- Two spare endpoints exist outside any four named endpoints once there are at least six. -/
theorem fresh_pair (size : 6 ≤ Fintype.card α) (a b c d : α) :
    ∃ x y : α, x ≠ y ∧
      a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ c ≠ x ∧ c ≠ y ∧ d ≠ x ∧ d ≠ y := by
  classical
  let S : Finset α := {a, b, c, d}
  have hcard : S.card ≤ 4 := by
    dsimp [S]
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le b ({c, d} : Finset α)
      have := Finset.card_insert_le c ({d} : Finset α)
      simp only [Finset.card_singleton] at *
      omega)
  have houtside : 1 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp houtside
  have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
    simpa [S, and_assoc] using (Finset.mem_sdiff.mp hx).2
  have hy' : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d := by
    simpa [S, and_assoc] using (Finset.mem_sdiff.mp hy).2
  exact ⟨x, y, hxy, hx'.1.symm, hy'.1.symm, hx'.2.1.symm, hy'.2.1.symm,
    hx'.2.2.1.symm, hy'.2.2.1.symm, hx'.2.2.2.symm, hy'.2.2.2.symm⟩

/-- Quantitative rigidity: even the gain half of adjacency lumpability forces
all allowed DCJ event rates to be within three times the gain oscillation. -/
theorem quantitative_rigidity (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) {ε : ℝ} (osc : GainOscillation q ε)
    {M N P R : Matching α} (first : DCJ M N) (second : DCJ P R) :
    |q M N - q P R| ≤ 3 * ε := by
  rcases first with ⟨a, b, hab, hM, rfl⟩
  rcases second with ⟨c, d, hcd, hP, rfl⟩
  obtain ⟨x, y, hxy, hax, hay, hbx, hby, hcx, hcy, hdx, hdy⟩ :=
    fresh_pair size a b c d
  obtain ⟨S, hSab, hSxy, hSeq⟩ := common_creation M hab hxy hax hay hbx hby
  obtain ⟨T, hTcd, hTxy, hTeq⟩ := common_creation M hcd hxy hcx hcy hdx hdy
  have h₁ := osc a b hab M S hM hSab
  have h₂ := osc x y hxy S T hSxy hTxy
  have h₃ := osc c d hcd T P hTcd hP
  rw [gain_eq q M hab hM, gain_eq q S hab hSab, hSeq] at h₁
  rw [gain_eq q S hxy hSxy, gain_eq q T hxy hTxy] at h₂
  rw [gain_eq q T hcd hTcd, gain_eq q P hcd hP, hTeq] at h₃
  have ht₁ := abs_sub_le (q M (force M a b)) (q S (force S x y)) (q P (force P c d))
  have ht₂ := abs_sub_le (q S (force S x y)) (q T (force T x y)) (q P (force P c d))
  linarith

theorem zero_gain_oscillation_uniform (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) (osc : GainOscillation q 0) : Uniform q := by
  classical
  by_cases hex : ∃ M N : Matching α, DCJ M N
  · obtain ⟨M, N, hMN⟩ := hex
    refine ⟨q M N, ?_⟩
    intro P R hPR
    have h := quantitative_rigidity size q osc hPR hMN
    have heq : q P R - q M N = 0 := abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))
    linarith
  · refine ⟨0, ?_⟩
    intro M N hMN
    exact (hex ⟨M, N, hMN⟩).elim

/-- A large event-rate discrepancy necessarily supplies a concrete failed
adjacency-gain equality. -/
theorem bias_witness (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) {ε : ℝ}
    {M N P R : Matching α} (first : DCJ M N) (second : DCJ P R)
    (gap : 3 * ε < |q M N - q P R|) :
    ∃ a b, a ≠ b ∧ ∃ S T : Matching α, S.mate a ≠ b ∧ T.mate a ≠ b ∧
      ε < |gain q S a b - gain q T a b| := by
  classical
  by_contra! h
  have osc : GainOscillation q ε := by
    intro a b hab S T hS hT
    exact h a b hab S T hS hT
  exact (not_lt_of_ge (quantitative_rigidity size q osc first second)) gap

/-- Main classification, for all state-dependent DCJ rates and all genome sizes ≥3. -/
theorem adjacency_lumpable_iff_uniform (size : 6 ≤ Fintype.card α)
    (q : Matching α → Matching α → ℝ) : AdjacencyLumpable q ↔ Uniform q := by
  constructor
  · intro h
    apply zero_gain_oscillation_uniform size q
    intro a b hab M N hM hN
    rw [(h a b hab).1 M N hM hN, sub_self, abs_zero]
  · exact uniform_lumpable q

end AdjacencyRigidity
