import ProfileDP.Profiles

namespace ProfileDP
noncomputable section

theorem shift_table_equivalent {q s r : ℕ} {T U : Table q s r}
    (h : TableEquivalent T U) (δ : Colors q s → Colors q r → ℤ) :
    TableEquivalent (shiftTable δ T) (shiftTable δ U) := by
  intro b
  exact equivalent_map (h b) _ (fun f g hfg a => add_le_add_right (hfg a) _)

theorem introduce_min_equivalent {q s r : ℕ} {T U : Table q s r}
    (h : TableEquivalent T U) : TableEquivalent (introduceMin T) (introduceMin U) := by
  intro b
  exact equivalent_map (h b) _ (fun f g hfg a => hfg (tailColor a))

theorem forget_min_equivalent {q s r : ℕ} [NeZero q] {T U : Table q s (r + 1)}
    (h : TableEquivalent T U) : TableEquivalent (forgetMin T) (forgetMin U) := by
  intro b
  exact equivalent_map (h b) _
    (fun f g hfg a => low_mono (fun c => hfg (consColor c a)))

theorem introduce_max_equivalent {q s r : ℕ} {T U : Table q s r}
    (h : TableEquivalent T U) : TableEquivalent (introduceMax T) (introduceMax U) :=
  fun b => h (tailColor b)

theorem forget_max_equivalent {q s r : ℕ} {T U : Table q (s + 1) r}
    (h : TableEquivalent T U) : TableEquivalent (forgetMax T) (forgetMax U) := by
  intro b
  exact equivalent_union (fun c => h (consColor c b))

theorem join_table_equivalent {q s r : ℕ} {T T' U U' : Table q s r}
    (hT : TableEquivalent T T') (hU : TableEquivalent U U') :
    TableEquivalent (joinTable T U) (joinTable T' U') := by
  intro b
  exact equivalent_sum (hT b) (hU b)

theorem rename_table_equivalent {q s r : ℕ} {T U : Table q s r}
    (h : TableEquivalent T U) (σ : Equiv.Perm (Fin s)) (τ : Equiv.Perm (Fin r)) :
    TableEquivalent (renameTable σ τ T) (renameTable σ τ U) := by
  intro b
  exact equivalent_map (h (b ∘ σ)) _ (fun f g hfg a => hfg (a ∘ τ))

/-- Structural induction covers every sequence of joins, edge introductions,
boundary permutations, and either kind of forgetting. There is no interchange
of a maximization with a minimization in the proof. -/
theorem evaluate_correct {q s r : ℕ} [NeZero q] (p : Program q s r) :
    TableEquivalent (evaluate p) (exhaustive p) := by
  induction p with
  | zero s r =>
      intro b
      exact compress_equivalent _
  | shift δ p ih =>
      intro b
      exact equivalent_trans (compress_equivalent _)
        (shift_table_equivalent ih δ b)
  | addMin p ih =>
      intro b
      exact equivalent_trans (compress_equivalent _) (introduce_min_equivalent ih b)
  | dropMin p ih =>
      intro b
      exact equivalent_trans (compress_equivalent _) (forget_min_equivalent ih b)
  | addMax p ih =>
      intro b
      exact equivalent_trans (compress_equivalent _) (introduce_max_equivalent ih b)
  | dropMax p ih =>
      intro b
      exact equivalent_trans (compress_equivalent _) (forget_max_equivalent ih b)
  | rename σ τ p ih =>
      intro b
      exact equivalent_trans (compress_equivalent _) (rename_table_equivalent ih σ τ b)
  | join p p' ih ih' =>
      intro b
      exact equivalent_trans (compress_equivalent _) (join_table_equivalent ih ih' b)

theorem program_optimum {q s r : ℕ} [NeZero q] (p : Program q s r)
    (b : Colors q s) (v : ℤ) :
    Optimal (evaluate p b) v ↔ Optimal (exhaustive p b) v :=
  equivalent_optimal (evaluate_correct p b) v

theorem evaluate_subset {q s r : ℕ} [NeZero q] (p : Program q s r) :
    ∀ b, evaluate p b ⊆ exhaustive p b := by
  induction p with
  | zero s r =>
      intro b
      exact compress_subset _
  | shift δ p ih =>
      intro b
      exact (compress_subset _).trans (map_family_subset (ih b) _)
  | addMin p ih =>
      intro b
      exact (compress_subset _).trans (map_family_subset (ih b) _)
  | dropMin p ih =>
      intro b
      exact (compress_subset _).trans (map_family_subset (ih b) _)
  | addMax p ih =>
      intro b
      exact (compress_subset _).trans (ih (tailColor b))
  | dropMax p ih =>
      intro b
      exact (compress_subset _).trans (union_family_subset (fun c => ih (consColor c b)))
  | rename σ τ p ih =>
      intro b
      exact (compress_subset _).trans (map_family_subset (ih (b ∘ σ)) _)
  | join p p' ih ih' =>
      intro b
      exact (compress_subset _).trans (sum_family_subset (ih b) (ih' b))

theorem table_record_bound {q s r : ℕ} [NeZero q] (T : Table q s r)
    (hbound : ∀ b, ∀ f ∈ T b, ∀ a, normalized f a ≤ (3 * r : ℕ)) :
    (∑ b : Colors q s, (compress (T b)).card) ≤
      q ^ s * (3 * r + 1) ^ (q ^ r) := by
  classical
  calc
    (∑ b : Colors q s, (compress (T b)).card) ≤
        ∑ _b : Colors q s, (3 * r + 1) ^ Fintype.card (Colors q r) := by
          apply Finset.sum_le_sum
          intro b hb
          exact compressed_card_bound (T b) (3 * r) (hbound b)
    _ = q ^ s * (3 * r + 1) ^ (q ^ r) := by simp [Colors]

end
end ProfileDP
